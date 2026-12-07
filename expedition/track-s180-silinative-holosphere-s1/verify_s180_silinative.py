#!/usr/bin/env python3
"""Track S180 (EXP-Q74a/b/c): Pure-Q Exact Oracle & sm_86 Zero-Spill Compile Gate.

Zero floats, zero bare asserts, zero ast.Div (/), pure Python 3 stdlib,
deterministic across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
"""
from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from typing import Any, Sequence


SCHEMA_VERDICT = "aletheia.s180.stage1_verdict.v1"
SCHEMA_CHECK = "aletheia.s180.oracle_check.v1"
SCHEMA_PTXAS = "silinative.s180.ptxas_zero_spill_receipt.v1"
ENERGY_POLICY = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
PREREG_PATH = TRACK_DIR.joinpath("PREREG_W22_SILINATIVE_HOLOSPHERE.json")
CU_PATH = TRACK_DIR.joinpath("silinative_a16_lora4_sm86.cu")
VERDICT_PATH = TRACK_DIR.joinpath("STAGE1_VERDICT.json")

MAX_STACK_BYTES = 0
MAX_SPILL_STORE_BYTES = 0
MAX_SPILL_LOAD_BYTES = 0
MAX_SMEM_BYTES = 20480
PLC_SCAN_DEADLINE_NS = 33333
EXPECTED_KERNEL_COUNT = 5

A16_MASKS: tuple[int, ...] = (0xFFFF, 0xAAAA, 0xCCCC, 0xF0F0, 0xFF00)
DATA_POSITIONS: tuple[int, ...] = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)

H4_INT: tuple[tuple[int, int, int, int], ...] = (
    (1, 1, 1, 1),
    (1, -1, 1, -1),
    (1, 1, -1, -1),
    (1, -1, -1, 1),
)

_RATIONAL_RE = re.compile(r"\A-?[0-9]+(?:/[1-9][0-9]*)?\Z")
_BINARY_SUFFIXES: frozenset[str] = frozenset((".o", ".so", ".a", ".out", ".exe", ".bin", ".ptx", ".cubin", ".fatbin"))
_WEIGHT_SUFFIXES: frozenset[str] = frozenset((".safetensors", ".pt", ".pth", ".ckpt", ".gguf"))


class S180OracleError(ValueError):
    """Fail-closed typed error for Track S180 verification."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S180OracleError(code, message)


def is_exact_int(v: Any) -> bool:
    return type(v) is int


def q_from(val: int | Fraction) -> Fraction:
    if type(val) is int:
        return Fraction(val, 1)
    require_ok(type(val) is Fraction, "BAD_Q_TYPE", f"expected int or Fraction, got {type(val).__name__}")
    return val


def q_div(a: int | Fraction, b: int | Fraction) -> Fraction:
    fa = q_from(a)
    fb = q_from(b)
    require_ok(fb.numerator != 0, "ZERO_DIV", "division by zero in pure-Q arithmetic")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def q_str(val: int | Fraction) -> str:
    fv = q_from(val)
    return f"{fv.numerator}/{fv.denominator}"


def parse_rational_q(raw: str) -> Fraction:
    require_ok(isinstance(raw, str), "BAD_Q_STR", "rational string required")
    require_ok(_RATIONAL_RE.match(raw) is not None, "BAD_Q_FORMAT", f"invalid rational token {raw!r}")
    if "/" in raw:
        num_s, den_s = raw.split("/", 1)
        return Fraction(int(num_s), int(den_s))
    return Fraction(int(raw), 1)


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def pretty_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_regular_bytes_nofollow(path: Path, max_bytes: int = 16 * 1024 * 1024) -> bytes:
    try:
        st = os.lstat(path)
    except OSError as exc:
        raise S180OracleError("FILE_MISSING", f"{path.name}: {exc}") from exc
    require_ok(not stat.S_ISLNK(st.st_mode), "SYMLINK_FORBIDDEN", f"symlink forbidden: {path.name}")
    require_ok(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"not a regular file: {path.name}")
    require_ok(st.st_nlink == 1, "HARDLINK_FORBIDDEN", f"hardlink forbidden: {path.name}")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(str(path), flags)
    try:
        fst = os.fstat(fd)
        require_ok(stat.S_ISREG(fst.st_mode), "NON_REGULAR_FD", f"non-regular fd: {path.name}")
        require_ok(fst.st_size <= max_bytes, "FILE_TOO_LARGE", f"{path.name} exceeds byte limit")
        raw = os.read(fd, max_bytes + 1)
    finally:
        os.close(fd)
    require_ok(len(raw) <= max_bytes, "FILE_TOO_LARGE", f"{path.name} exceeded read cap")
    return raw


def parse_strict_json_bytes(raw: bytes, label: str = "json") -> Any:
    require_ok(len(raw.strip()) > 0, "EMPTY_JSON", f"{label}: empty JSON")
    require_ok(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: BOM forbidden")
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CRLF forbidden")
    text = raw.decode("utf-8", "strict")

    def no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            require_ok(k not in out, "JSON_DUP_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    def reject_const(tok: str) -> Any:
        raise S180OracleError("JSON_NONFINITE", f"{label}: non-finite JSON token {tok!r}")

    def reject_float(tok: str) -> Any:
        raise S180OracleError("JSON_FLOAT_FORBIDDEN", f"{label}: float literal forbidden {tok!r}")

    try:
        obj = json.loads(
            text,
            object_pairs_hook=no_dup_pairs,
            parse_constant=reject_const,
            parse_float=reject_float,
        )
    except S180OracleError:
        raise
    except (ValueError, UnicodeDecodeError, RecursionError) as exc:
        raise S180OracleError("JSON_PARSE_ERR", f"{label}: {exc}") from exc
    require_ok(isinstance(obj, dict), "JSON_ROOT_NOT_DICT", f"{label}: root must be object")
    return obj


# ----------------------------------------------------------------------------
# Static AST & Workspace Hygiene Verification
# ----------------------------------------------------------------------------


def verify_python_source_ast_purity(py_path: Path) -> dict[str, int]:
    raw = read_regular_bytes_nofollow(py_path)
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"{py_path.name}: CRLF detected")
    src = raw.decode("utf-8", "strict")
    tree = ast.parse(src, filename=py_path.name)
    bare_asserts = 0
    float_consts = 0
    div_nodes = 0
    float_calls = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Div):
            div_nodes += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
    require_ok(bare_asserts == 0, "BARE_ASSERT_FORBIDDEN", f"{py_path.name}: {bare_asserts} bare asserts")
    require_ok(float_consts == 0, "FLOAT_LITERAL_FORBIDDEN", f"{py_path.name}: {float_consts} float literals")
    require_ok(div_nodes == 0, "AST_DIV_FORBIDDEN", f"{py_path.name}: {div_nodes} ast.Div nodes")
    require_ok(float_calls == 0, "FLOAT_CALL_FORBIDDEN", f"{py_path.name}: {float_calls} float() calls")
    return {
        "bare_asserts": bare_asserts,
        "float_consts": float_consts,
        "div_nodes": div_nodes,
        "float_calls": float_calls,
    }


def check_clean_dir_hygiene(target_dir: Path) -> dict[str, int]:
    require_ok(target_dir.is_dir() and not target_dir.is_symlink(), "DIR_INVALID", f"invalid dir: {target_dir.name}")
    elf_count = 0
    weight_count = 0
    pycache_count = 0
    symlink_count = 0
    for root, dirs, files in os.walk(target_dir, followlinks=False):
        if "__pycache__" in dirs:
            pycache_count += 1
        for d in dirs:
            if Path(root).joinpath(d).is_symlink():
                symlink_count += 1
        for fn in files:
            fp = Path(root).joinpath(fn)
            if fp.is_symlink():
                symlink_count += 1
                continue
            suf = fp.suffix.lower()
            if suf in _BINARY_SUFFIXES:
                elf_count += 1
            if suf in _WEIGHT_SUFFIXES:
                weight_count += 1
            raw_head = read_regular_bytes_nofollow(fp, max_bytes=32 * 1024 * 1024)[:4]
            if raw_head == b"\x7fELF":
                elf_count += 1
    require_ok(elf_count == 0, "ELF_PRESENT", f"found {elf_count} ELF/binary files")
    require_ok(weight_count == 0, "WEIGHTS_PRESENT", f"found {weight_count} weight files")
    require_ok(pycache_count == 0, "PYCACHE_PRESENT", f"found {pycache_count} __pycache__ dirs")
    require_ok(symlink_count == 0, "SYMLINK_PRESENT", f"found {symlink_count} symlinks")
    return {
        "elf_count": elf_count,
        "weight_count": weight_count,
        "pycache_count": pycache_count,
        "symlink_count": symlink_count,
    }


def verify_cuda_source_static_invariants(cu_path: Path) -> dict[str, Any]:
    raw = read_regular_bytes_nofollow(cu_path)
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"{cu_path.name}: CRLF detected")
    text = raw.decode("utf-8", "strict")

    # Verify zero dynamic allocations inside silinative_decode_step_zero_malloc
    m_dec = re.search(
        r"int\s+silinative_decode_step_zero_malloc\s*\([^)]*\)\s*\{(.*?)\n\}",
        text,
        flags=re.DOTALL,
    )
    require_ok(m_dec is not None, "DECODE_FN_MISSING", "silinative_decode_step_zero_malloc missing")
    dec_body = m_dec.group(1)
    for forbidden in ("malloc(", "calloc(", "realloc(", "free(", "cudaMalloc(", "cudaFree(", "new ", "delete "):
        require_ok(forbidden not in dec_body, "DYNAMIC_ALLOC_IN_DECODE", f"found {forbidden!r} in decode loop")
    require_ok("cudaGraphLaunch(" in dec_body, "CUDA_GRAPH_MISSING", "cudaGraphLaunch missing in decode loop")

    # Verify G-ALIGN-3 single HBM read of x per K-tile in both fused GEMV kernels
    for kname in ("silinative_a16_h4_lora4_fp32_gemv_sm86", "silinative_a16_h4_lora4_dp4a_gemv_sm86"):
        m_k = re.search(rf"void\s+{kname}\s*\((.*?)\n\}}", text, flags=re.DOTALL)
        require_ok(m_k is not None, "KERNEL_MISSING", f"missing kernel {kname}")
        k_body = m_k.group(1)
        n_x_reads = len(re.findall(r"__ldg\(&x_g4\[", k_body))
        require_ok(n_x_reads == 1, "EXTRA_X_HBM_READ", f"{kname}: expected 1 x_g4 HBM load, found {n_x_reads}")
        require_ok("a16_secded_lop3_popc_syndrome" in k_body, "LOP3_POPC_MISSING", f"{kname}: missing LOP3+POPC SECDED")
        require_ok("a_rot_f4" in k_body and "smem_x_rot4" in k_body, "GALIGN3_FRAME_MISSING", f"{kname}: missing shared H_4 frame")

    # Verify G-ALIGN-2 Cayley-Woodbury partial-pivoted kernel present
    require_ok("silinative_cayley_woodbury_r4_sm86" in text, "WOODBURY_KERNEL_MISSING", "missing G-ALIGN-2 kernel")
    require_ok("smem_M[8][9]" in text, "WOODBURY_SMEM_MISSING", "missing 8x9 SMEM Woodbury system")

    return {
        "cu_sha256": sha256_bytes(raw),
        "decode_loop_zero_malloc": True,
        "cuda_graph_launch_present": True,
        "single_hbm_x_read_verified": True,
        "lop3_popc_secded_verified": True,
    }


# ----------------------------------------------------------------------------
# EXP-Q74a: Pure-Q Cayley-SU(2), Re_sil, Static Arena, & 30 kHz PLC Governance
# ----------------------------------------------------------------------------


def align_up_256(n: int) -> int:
    require_ok(is_exact_int(n) and n >= 0, "BAD_ALIGN_ARG", "align_up_256 expects non-negative int")
    return (n + 255) & (~255)


def compute_arena_layout_q(n_layers: int, d_model: int, n_heads: int, d_ff: int, vocab_out: int) -> dict[str, int]:
    require_ok(all(is_exact_int(x) and x > 0 for x in (n_layers, d_model, n_heads, d_ff, vocab_out)), "BAD_MODEL_DIMS", "positive int dims required")
    require_ok(d_model % (32 * n_heads) == 0 or d_model == n_heads * 32, "BAD_HEAD_DIM", "d_model must equal 32 * n_heads")
    sz_conv = 4 * d_model * 4
    sz_sfast = n_layers * n_heads * 1024 * 4
    sz_ustate = n_layers * n_heads * 32 * 4
    sz_kring = n_layers * n_heads * 256 * 4
    sz_vring = n_layers * n_heads * 256 * 4
    sz_state_floats = sz_conv + sz_sfast + sz_ustate + sz_kring + sz_vring
    state_snapshot_bytes = sz_state_floats + 4

    cursor = 0
    for blk in (sz_conv, sz_sfast, sz_ustate, sz_kring, sz_vring, sz_state_floats + 256):
        cursor += align_up_256(blk)
    for scratch in (
        d_model * 4,
        d_model * 4,
        d_model * 4,
        d_model * 4,
        3 * n_heads * 4,
        d_model * 4,
        d_ff * 4,
        d_ff * 4,
        vocab_out * 4,
    ):
        cursor += align_up_256(scratch)
    cursor += 4 * 256
    return {
        "total_slab_bytes": cursor,
        "state_snapshot_bytes": state_snapshot_bytes,
        "s_fast_all_layers_bytes": sz_sfast,
        "hbm_vocab_bytes": 0,
    }


def cayley_su2_q(w: Sequence[int | Fraction]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    require_ok(len(w) == 3, "BAD_W3", "Cayley-SU(2) requires 3-vector generator")
    wq = tuple(q_from(v) for v in w)
    w2 = sum(v * v for v in wq)
    denom = Fraction(1, 1) + w2
    return (
        q_div(Fraction(1, 1) - w2, denom),
        q_div(2 * wq[0], denom),
        q_div(2 * wq[1], denom),
        q_div(2 * wq[2], denom),
    )


def quat_mul_q(
    a: tuple[Fraction, Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    return (
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
        a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
    )


def quat_norm_sq_q(q: tuple[Fraction, Fraction, Fraction, Fraction]) -> Fraction:
    return sum(c * c for c in q)


def verify_cayley_su2_transport_q() -> dict[str, Any]:
    generators = (
        (Fraction(1, 2), Fraction(-1, 3), Fraction(1, 4)),
        (Fraction(3, 5), Fraction(0, 1), Fraction(-2, 7)),
        (Fraction(-1, 8), Fraction(5, 6), Fraction(1, 2)),
    )
    q_cur = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
    vec = (Fraction(3, 4), Fraction(-1, 2), Fraction(5, 8), Fraction(-3, 16))
    vec_norm2 = quat_norm_sq_q(vec)

    for w in generators:
        du = cayley_su2_q(w)
        require_ok(quat_norm_sq_q(du) == Fraction(1, 1), "CAYLEY_UNIT_FAIL", "Cayley du not unit norm")
        q_cur = quat_mul_q(du, q_cur)
        require_ok(quat_norm_sq_q(q_cur) == Fraction(1, 1), "CAYLEY_STATE_DRIFT", "SU(2) state drifted off S^3")
        q_conj = (q_cur[0], -q_cur[1], -q_cur[2], -q_cur[3])
        transported = quat_mul_q(quat_mul_q(q_cur, vec), q_conj)
        require_ok(quat_norm_sq_q(transported) == vec_norm2, "TRANSPORT_NORM_FAIL", "SU(2) transport broke norm")

    arena_15m = compute_arena_layout_q(6, 512, 16, 800, 256)
    require_ok(arena_15m["state_snapshot_bytes"] == 610308, "ARENA_SNAPSHOT_MISMATCH", "expected 610308 B snapshot")
    re_sil_native = q_div(0, 16896)
    re_sil_v3 = q_div(74880, 16896)
    re_sil_rope = q_div(532480 + 73728, 16896)
    require_ok(re_sil_native == Fraction(0, 1) and re_sil_native < re_sil_v3 < re_sil_rope, "RESIL_ORDER_FAIL", "Re_sil ordering failed")
    return {
        "su2_chain_steps": len(generators),
        "exact_unit_norm_q": q_str(quat_norm_sq_q(q_cur)),
        "arena_15m_slab_bytes": arena_15m["total_slab_bytes"],
        "arena_15m_snapshot_bytes": arena_15m["state_snapshot_bytes"],
        "re_sil_silinative_q": q_str(re_sil_native),
        "re_sil_holosphere_v3_q": q_str(re_sil_v3),
        "re_sil_rope_ngpt_q": q_str(re_sil_rope),
    }


def run_plc_scan_cycle_step_q(
    gov: dict[str, Any],
    *,
    target_q16: int,
    err_q16: int,
    elapsed_ns: int,
    ded_count: int,
) -> str:
    require_ok(is_exact_int(target_q16) and is_exact_int(err_q16), "PLC_BAD_INT", "integer Q16 expected")
    require_ok(is_exact_int(elapsed_ns) and elapsed_ns >= 0, "PLC_BAD_NS", "non-negative elapsed_ns expected")
    require_ok(is_exact_int(ded_count) and ded_count >= 0, "PLC_BAD_DED", "non-negative ded_count expected")

    if ded_count > 0:
        gov["safe_halted"] = True
        gov["halt_count"] = gov["halt_count"] + 1
        return "SAFE_HALT_DED_ROLLBACK"
    if elapsed_ns > gov["scan_deadline_ns"]:
        gov["safe_halted"] = True
        gov["halt_count"] = gov["halt_count"] + 1
        return "SAFE_HALT_DEADLINE_OVERRUN"

    integ = gov["piwl_integ_q16"]
    lim_max = gov["piwl_lim_max_q16"]
    lim_min = gov["piwl_lim_min_q16"]
    sat_hi = (integ >= lim_max) and (err_q16 > 0)
    sat_lo = (integ <= lim_min) and (err_q16 < 0)
    if (not sat_hi) and (not sat_lo):
        nxt = integ + err_q16
        if nxt > lim_max:
            nxt = lim_max
        if nxt < lim_min:
            nxt = lim_min
        gov["piwl_integ_q16"] = nxt

    kr = gov["slew_kr_q16"]
    cur = gov["current_val_q16"]
    diff = target_q16 - cur
    if diff > kr:
        gov["current_val_q16"] = cur + kr
        return "RAMP_SLEW_CAPPED"
    if diff < -kr:
        gov["current_val_q16"] = cur - kr
        return "RAMP_SLEW_CAPPED"
    gov["current_val_q16"] = target_q16
    return "CONTINUE"


def verify_plc_governance_q() -> dict[str, Any]:
    gov = {
        "slew_kr_q16": 3,
        "current_val_q16": 0,
        "piwl_integ_q16": 0,
        "piwl_lim_min_q16": -10,
        "piwl_lim_max_q16": 10,
        "scan_deadline_ns": PLC_SCAN_DEADLINE_NS,
        "halt_count": 0,
        "safe_halted": False,
    }
    actions: list[str] = []
    # Ramp target=10 with KR=3 -> [3, 6, 9, 10] (never exceeds step 3!)
    for _ in range(4):
        actions.append(run_plc_scan_cycle_step_q(gov, target_q16=10, err_q16=5, elapsed_ns=20000, ded_count=0))
    require_ok(gov["current_val_q16"] == 10, "RMP_TARGET_FAIL", "FT_RMP did not reach 10")
    require_ok(actions == ["RAMP_SLEW_CAPPED", "RAMP_SLEW_CAPPED", "RAMP_SLEW_CAPPED", "CONTINUE"], "RMP_SEQ_FAIL", "FT_RMP sequence mismatch")
    # Drive integrator into saturation + clamp against windup, then reverse immediately
    for _ in range(10):
        run_plc_scan_cycle_step_q(gov, target_q16=10, err_q16=5, elapsed_ns=20000, ded_count=0)
    require_ok(gov["piwl_integ_q16"] == 10, "PIWL_CLAMP_FAIL", "FT_PIWL failed clamp at 10")
    run_plc_scan_cycle_step_q(gov, target_q16=10, err_q16=-2, elapsed_ns=20000, ded_count=0)
    require_ok(gov["piwl_integ_q16"] == 8, "PIWL_REVERSAL_LAG", "FT_PIWL reversal lagged")

    # Overrun control -> 0-cycle SafeHalt
    gov_over = dict(gov)
    act_over = run_plc_scan_cycle_step_q(gov_over, target_q16=10, err_q16=0, elapsed_ns=33334, ded_count=0)
    require_ok(act_over == "SAFE_HALT_DEADLINE_OVERRUN" and gov_over["safe_halted"], "PLC_OVERRUN_FAIL", "deadline overrun missed")

    # DED control -> 0-cycle SafeHalt
    gov_ded = dict(gov)
    act_ded = run_plc_scan_cycle_step_q(gov_ded, target_q16=10, err_q16=0, elapsed_ns=10000, ded_count=1)
    require_ok(act_ded == "SAFE_HALT_DED_ROLLBACK" and gov_ded["safe_halted"], "PLC_DED_FAIL", "DED SafeHalt missed")

    return {
        "ft_rmp_steps_k10_kr3": 4,
        "ft_piwl_zero_lag_reversal": True,
        "overrun_safehalt_verified": True,
        "ded_safehalt_verified": True,
    }


# ----------------------------------------------------------------------------
# EXP-Q74b: Exact [16, 11, 4] Extended Hamming 1-LOP3 + 5-POPC Oracle
# ----------------------------------------------------------------------------


def a16_encode_data11(data11: int) -> int:
    require_ok(is_exact_int(data11) and 0 <= data11 < 2048, "BAD_DATA11", "data11 must be in 0..2047")
    odd16 = 0
    for i, pos in enumerate(DATA_POSITIONS):
        if (data11 >> i) & 1:
            odd16 |= 1 << pos
    for p_bit, mask in zip((1, 2, 4, 8), A16_MASKS[1:]):
        if (odd16 & mask).bit_count() & 1:
            odd16 |= 1 << p_bit
    if odd16.bit_count() & 1:
        odd16 |= 1
    return odd16


def pack_a16_block16(signed_nibbles: Sequence[int]) -> int:
    require_ok(len(signed_nibbles) == 16, "BAD_NIB_LEN", "need 16 nibbles")
    w64 = 0
    for j, v in enumerate(signed_nibbles):
        require_ok(is_exact_int(v) and -7 <= v <= 7, "BAD_NIB_VAL", f"nibble {v} out of [-7, 7]")
        u4 = v & 0xF
        w64 |= u4 << (4 * j)
    return w64


def a16_lop3_popc_syndrome_q(w64: int) -> int:
    require_ok(is_exact_int(w64) and 0 <= w64 < (1 << 64), "BAD_U64", "w64 must be uint64")
    w0 = w64 & 0xFFFFFFFF
    w1 = (w64 >> 32) & 0xFFFFFFFF
    px = (w0 ^ w1) & 0x11111111  # exact LOP3 0x28: (w0 ^ w1) & 0x11111111
    p0 = px.bit_count() & 1
    s0 = (px & 0x10101010).bit_count() & 1
    s1 = (px & 0x11001100).bit_count() & 1
    s2 = (px & 0x11110000).bit_count() & 1
    s3 = (w1 & 0x11111111).bit_count() & 1
    return p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4)


def a16_bitmask_syndrome_q(odd16: int) -> int:
    require_ok(is_exact_int(odd16) and 0 <= odd16 <= 0xFFFF, "BAD_ODD16", "odd16 must be uint16")
    syn = 0
    for idx, mask in enumerate(A16_MASKS):
        if (odd16 & mask).bit_count() & 1:
            syn |= 1 << idx
    return syn


def a16_repair_sec_or_fail_ded(w64: int) -> tuple[int, str, int]:
    syn = a16_lop3_popc_syndrome_q(w64)
    if syn == 0:
        return w64, "CLEAN", 0
    if (syn & 1) == 1:
        j = (syn >> 1) & 15
        healed = w64 ^ (1 << (4 * j))
        require_ok(a16_lop3_popc_syndrome_q(healed) == 0, "SEC_HEAL_FAILED", "SEC repair failed")
        return healed, "SEC_HEALED", syn
    return w64, "DED_DETECTED", syn


def verify_a16_secded_exhaustive() -> dict[str, Any]:
    # Exhaustive check across ALL 2^11 = 2048 [16, 11, 4] codewords!
    for data11 in range(2048):
        odd16 = a16_encode_data11(data11)
        require_ok(a16_bitmask_syndrome_q(odd16) == 0, "A16_ENCODE_FAIL", f"bad codeword {data11}")
        # Pack nibbles using upper bits (2*k + parity_bit) in [-7, 7]
        nibs: list[int] = []
        for j in range(16):
            lsb = (odd16 >> j) & 1
            val = lsb if lsb == 1 else -2
            nibs.append(val)
        w64 = pack_a16_block16(nibs)
        require_ok(a16_lop3_popc_syndrome_q(w64) == 0, "LOP3_POPC_PARITY_FAIL", f"mismatch at {data11}")

    # Test all 16 single-bit flips & representative 2-bit flips on a witness codeword
    witness_odd = a16_encode_data11(0x5A3)
    witness_w64 = pack_a16_block16([((witness_odd >> j) & 1) * 3 - 2 for j in range(16)])
    for j in range(16):
        corrupted = witness_w64 ^ (1 << (4 * j))
        healed, status, syn = a16_repair_sec_or_fail_ded(corrupted)
        require_ok(status == "SEC_HEALED" and (syn >> 1) == j and healed == witness_w64, "SEC_ALL16_FAIL", f"failed j={j}")

    for j0, j1 in ((0, 1), (3, 13), (7, 15)):
        ded_w64 = witness_w64 ^ (1 << (4 * j0)) ^ (1 << (4 * j1))
        _, status, syn = a16_repair_sec_or_fail_ded(ded_w64)
        require_ok(status == "DED_DETECTED" and syn != 0 and (syn & 1) == 0, "DED_FAIL", f"missed DED ({j0},{j1})")

    return {
        "exhaustive_codewords_checked": 2048,
        "single_bit_sec_positions_healed": 16,
        "double_bit_ded_detected": 3,
    }


# ----------------------------------------------------------------------------
# EXP-Q74c: Pure-Q Verification of G-ALIGN-1, G-ALIGN-2, and G-ALIGN-3
# ----------------------------------------------------------------------------


def hadamard4_apply_q(vec4: Sequence[int | Fraction], *, half_scale: bool = True) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    require_ok(len(vec4) == 4, "BAD_VEC4", "need length-4 vector")
    v = tuple(q_from(x) for x in vec4)
    scale = Fraction(1, 2) if half_scale else Fraction(1, 1)
    return tuple(
        scale * (H4_INT[r][0] * v[0] + H4_INT[r][1] * v[1] + H4_INT[r][2] * v[2] + H4_INT[r][3] * v[3])
        for r in range(4)
    )  # type: ignore[return-value]


def block_h4_apply_vec_q(vec: Sequence[int | Fraction], *, half_scale: bool = True) -> list[Fraction]:
    require_ok(len(vec) > 0 and len(vec) % 4 == 0, "BAD_H4_LEN", "vector length must be positive multiple of 4")
    out: list[Fraction] = []
    for k in range(0, len(vec), 4):
        out.extend(hadamard4_apply_q(vec[k : k + 4], half_scale=half_scale))
    return out


def quantize_block_h4_round_q(mat: Sequence[Sequence[Fraction]], *, qmax: int = 7) -> dict[str, Any]:
    """Exact pure-Q Block-H4 symmetric group-16 quantizer (round-half-away-from-zero in Fraction)."""
    m_rows = len(mat)
    k_cols = len(mat[0])
    require_ok(k_cols % 16 == 0, "BAD_QUANT_COLS", "cols must be multiple of 16")
    deq_mat: list[list[Fraction]] = []
    max_crest = Fraction(0, 1)
    total_mse = Fraction(0, 1)

    for r in range(m_rows):
        row = mat[r]
        deq_row: list[Fraction] = []
        for g0 in range(0, k_cols, 16):
            blk = row[g0 : g0 + 16]
            rot = block_h4_apply_vec_q(blk, half_scale=True)
            abs_rot = [abs(x) for x in rot]
            amax = max(abs_rot)
            if amax > 0:
                mean_abs = q_div(sum(abs_rot), 16)
                crest = q_div(amax, mean_abs)
                if crest > max_crest:
                    max_crest = crest
            sc = q_div(amax, qmax) if amax > 0 else Fraction(1, 1)
            q_ints: list[int] = []
            for x in rot:
                ratio = q_div(x, sc)
                # Exact symmetric round-half-away-from-zero in Q
                if ratio >= 0:
                    qi = (2 * ratio.numerator + ratio.denominator) // (2 * ratio.denominator)
                else:
                    neg = -ratio
                    qi = -((2 * neg.numerator + neg.denominator) // (2 * neg.denominator))
                if qi > qmax:
                    qi = qmax
                if qi < -qmax:
                    qi = -qmax
                q_ints.append(qi)
            rec = block_h4_apply_vec_q([qi * sc for qi in q_ints], half_scale=True)
            for orig_v, rec_v in zip(blk, rec):
                diff = orig_v - rec_v
                total_mse += diff * diff
            deq_row.extend(rec)
        deq_mat.append(deq_row)
    return {"deq": deq_mat, "total_sq_err": total_mse, "max_group_crest": max_crest}


def verify_g_align_1_bulk_plus_needle_q() -> dict[str, Any]:
    """G-ALIGN-1: Peel rank-4 anisotropic needle B_0 A_0 BEFORE Block-H4 quantization."""
    rng = random.Random(18001)
    m_rows, k_cols = 16, 16
    # Isotropic integer bulk in [-3, 3]
    w_bulk = [[Fraction(rng.randint(-3, 3), 1) for _ in range(k_cols)] for _ in range(m_rows)]
    # Rank-4 anisotropic needles aligned with H_4 modes in cols 0..3 (worst-case post-H4 outlier spikes!)
    b0 = [[Fraction(0, 1) for _ in range(4)] for _ in range(m_rows)]
    a0 = [[Fraction(0, 1) for _ in range(k_cols)] for _ in range(4)]
    for r_idx in range(4):
        b0[r_idx][r_idx] = Fraction(40, 1)
        b0[r_idx + 4][r_idx] = Fraction(-30, 1)
        for c in range(4):
            a0[r_idx][c] = Fraction(2 * H4_INT[r_idx][c], 1)

    w_full = [
        [
            w_bulk[i][j] + sum(b0[i][r_idx] * a0[r_idx][j] for r_idx in range(4))
            for j in range(k_cols)
        ]
        for i in range(m_rows)
    ]

    raw_q = quantize_block_h4_round_q(w_full, qmax=7)
    peeled_input = [[w_full[i][j] - sum(b0[i][r_idx] * a0[r_idx][j] for r_idx in range(4)) for j in range(k_cols)] for i in range(m_rows)]
    require_ok(peeled_input == w_bulk, "GALIGN1_PEEL_MISMATCH", "peeled matrix mismatch")
    peeled_q = quantize_block_h4_round_q(peeled_input, qmax=7)

    raw_mse = q_div(raw_q["total_sq_err"], m_rows * k_cols)
    peeled_mse = q_div(peeled_q["total_sq_err"], m_rows * k_cols)
    require_ok(peeled_mse < raw_mse, "GALIGN1_MSE_NOT_IMPROVED", "peeled MSE did not beat raw MSE")
    require_ok(peeled_q["max_group_crest"] < raw_q["max_group_crest"], "GALIGN1_CREST_FAIL", "crest did not strictly drop")
    improvement = q_div(raw_mse, peeled_mse)
    return {
        "raw_mse_q": q_str(raw_mse),
        "peeled_mse_q": q_str(peeled_mse),
        "mse_reduction_ratio_q": q_str(improvement),
        "raw_max_crest_q": q_str(raw_q["max_group_crest"]),
        "peeled_max_crest_q": q_str(peeled_q["max_group_crest"]),
    }


def solve_linear_system_pivoted_q(mat_a: Sequence[Sequence[Fraction]], vec_b: Sequence[Fraction]) -> tuple[list[Fraction], Fraction]:
    """Exact pure-Q partial-pivoted Gauss-Jordan solver returning (solution, det(A))."""
    n = len(mat_a)
    require_ok(n > 0 and len(vec_b) == n, "BAD_LIN_SYS", "dimension mismatch")
    aug = [[q_from(mat_a[r][c]) for c in range(n)] + [q_from(vec_b[r])] for r in range(n)]
    det = Fraction(1, 1)
    for col in range(n):
        piv = col
        best = abs(aug[col][col])
        for r in range(col + 1, n):
            cand = abs(aug[r][col])
            if cand > best:
                best = cand
                piv = r
        require_ok(best != 0, "SINGULAR_MATRIX", f"zero pivot at column {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = -det
        pv = aug[col][col]
        det *= pv
        for c in range(col, n + 1):
            aug[col][c] = q_div(aug[col][c], pv)
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c in range(col, n + 1):
                    aug[r][c] -= fac * aug[col][c]
    return [aug[r][n] for r in range(n)], det


def cayley_woodbury_r4_exact_q(
    x: Sequence[Fraction],
    a_mat: Sequence[Sequence[Fraction]],
    b_mat: Sequence[Sequence[Fraction]],
    alpha_scale: Fraction = Fraction(1, 1),
    *,
    require_skew: bool = True,
) -> dict[str, Any]:
    """Exact pure-Q G-ALIGN-2 Skew-Symmetric Cayley-Woodbury rank-2r retraction."""
    d_dim = len(x)
    rank = 4
    require_ok(len(a_mat) == d_dim and len(b_mat) == d_dim, "WOODBURY_DIM_ERR", "A/B row mismatch")
    for row_a, row_b in zip(a_mat, b_mat):
        require_ok(len(row_a) == rank and len(row_b) == rank, "WOODBURY_RANK_ERR", "rank must be 4")

    # Build explicit Omega = alpha * (B A^T - A B^T) and verify skew-symmetry
    omega = [
        [
            alpha_scale * sum(b_mat[i][k] * a_mat[j][k] - a_mat[i][k] * b_mat[j][k] for k in range(rank))
            for j in range(d_dim)
        ]
        for i in range(d_dim)
    ]
    if require_skew:
        for i in range(d_dim):
            for j in range(d_dim):
                require_ok(omega[i][j] + omega[j][i] == 0, "NOT_SKEW_SYMMETRIC", "Omega failed skew-symmetry")

    # U = [B, -A] (d x 8), V = [A, B] (d x 8)
    u_mat = [[b_mat[i][k] for k in range(rank)] + [-a_mat[i][k] for k in range(rank)] for i in range(d_dim)]
    v_mat = [[a_mat[i][k] for k in range(rank)] + [b_mat[i][k] for k in range(rank)] for i in range(d_dim)]

    half_s = q_div(alpha_scale, 2)
    m_8x8 = [
        [
            (Fraction(1, 1) if r == c else Fraction(0, 1))
            - half_s * sum(v_mat[i][r] * u_mat[i][c] for i in range(d_dim))
            for c in range(8)
        ]
        for r in range(8)
    ]
    z_8 = [sum(v_mat[i][r] * x[i] for i in range(d_dim)) for r in range(8)]
    c_8, det_m = solve_linear_system_pivoted_q(m_8x8, z_8)
    require_ok(det_m >= 1, "WOODBURY_DET_LT_1", f"expected det(M) >= 1, got {det_m}")

    y = [
        x[i] + alpha_scale * sum(u_mat[i][k] * c_8[k] for k in range(8))
        for i in range(d_dim)
    ]

    # Verify exact full-space Cayley equation (I - 0.5 Omega) y == (I + 0.5 Omega) x
    half = Fraction(1, 2)
    for i in range(d_dim):
        lhs = y[i] - half * sum(omega[i][j] * y[j] for j in range(d_dim))
        rhs = x[i] + half * sum(omega[i][j] * x[j] for j in range(d_dim))
        require_ok(lhs == rhs, "CAYLEY_EQ_FAIL", f"Woodbury solution violated full Cayley equation at row {i}")

    x_norm2 = sum(v * v for v in x)
    y_norm2 = sum(v * v for v in y)
    require_ok(x_norm2 == y_norm2, "WOODBURY_NORM_DRIFT", f"norm^2 drifted: {x_norm2} vs {y_norm2}")
    return {"y": y, "x_norm2": x_norm2, "y_norm2": y_norm2, "det_m": det_m, "m_8x8": m_8x8}


def verify_g_align_2_cayley_woodbury_q() -> dict[str, Any]:
    rng = random.Random(18002)
    d_dim = 16
    x = [Fraction(rng.randint(-5, 5), 4) for _ in range(d_dim)]
    a_mat = [[Fraction(rng.randint(-3, 3), 2) for _ in range(4)] for _ in range(d_dim)]
    b_mat = [[Fraction(rng.randint(-3, 3), 2) for _ in range(4)] for _ in range(d_dim)]
    res_gen = cayley_woodbury_r4_exact_q(x, a_mat, b_mat, alpha_scale=Fraction(3, 4))

    # Adversarial singular 4x4 top-left corner control: I_4 - 0.5 A^T B == 0!
    # Choose A[:, k] = 2 * e_k, B[:, k] = e_k (unit basis columns -> A^T B = 2 I_4 -> I_4 - 0.5 A^T B = 0)
    a_sing = [[Fraction(2, 1) if i == k else Fraction(0, 1) for k in range(4)] for i in range(d_dim)]
    b_sing = [[Fraction(1, 1) if i == k else Fraction(0, 1) for k in range(4)] for i in range(d_dim)]
    res_sing = cayley_woodbury_r4_exact_q(x, a_sing, b_sing, alpha_scale=Fraction(1, 1))
    top_left_zero = all(res_sing["m_8x8"][r][c] == 0 for r in range(4) for c in range(4))
    require_ok(top_left_zero, "SING_CORNER_SETUP_ERR", "top-left 4x4 was not zero")
    require_ok(res_sing["det_m"] >= 1, "SING_CORNER_DET_FAIL", "expected det >= 1")
    return {
        "generic_x_norm2_q": q_str(res_gen["x_norm2"]),
        "generic_y_norm2_q": q_str(res_gen["y_norm2"]),
        "generic_det_m_q": q_str(res_gen["det_m"]),
        "singular_corner_4x4_zero": top_left_zero,
        "singular_corner_det_m_q": q_str(res_sing["det_m"]),
        "singular_corner_x_norm2_q": q_str(res_sing["x_norm2"]),
        "singular_corner_y_norm2_q": q_str(res_sing["y_norm2"]),
    }


def verify_g_align_3_shared_h4_frame_q() -> dict[str, Any]:
    """G-ALIGN-3: Exact pure-Q algebraic equivalence of shared H_4 register frame."""
    # Verify (0.5 * H_4)^2 == I_4
    for r in range(4):
        e = [Fraction(1 if i == r else 0, 1) for i in range(4)]
        twice = hadamard4_apply_q(hadamard4_apply_q(e, half_scale=True), half_scale=True)
        require_ok(list(twice) == e, "H4_INVOLUTION_FAIL", "0.5 * H4 failed involution")

    rng = random.Random(18003)
    m_rows, k_cols = 8, 32
    x = [Fraction(rng.randint(-7, 7), 4) for _ in range(k_cols)]
    wq_nib = [[rng.randint(-7, 7) for _ in range(k_cols)] for _ in range(m_rows)]
    scales = [[Fraction(rng.randint(1, 5), 8) for _ in range(k_cols // 16)] for _ in range(m_rows)]
    a_orig = [[Fraction(rng.randint(-4, 4), 3) for _ in range(k_cols)] for _ in range(4)]
    b_orig = [[Fraction(rng.randint(-4, 4), 3) for _ in range(4)] for _ in range(m_rows)]
    lora_alpha = Fraction(1, 4)

    # Path 1 (Reference): dequantize weights W = s * (0.5 H_4 W_q), compute W x + alpha B (A x)
    y_ref: list[Fraction] = []
    u_ref = [sum(a_orig[r][j] * x[j] for j in range(k_cols)) for r in range(4)]
    for i in range(m_rows):
        w_row: list[Fraction] = []
        for g in range(k_cols // 16):
            blk_q = [Fraction(wq_nib[i][g * 16 + t], 1) for t in range(16)]
            blk_rot = block_h4_apply_vec_q(blk_q, half_scale=True)
            w_row.extend(scales[i][g] * v for v in blk_rot)
        bulk_val = sum(w_row[j] * x[j] for j in range(k_cols))
        tan_val = lora_alpha * sum(b_orig[i][r] * u_ref[r] for r in range(4))
        y_ref.append(bulk_val + tan_val)

    # Path 2 (G-ALIGN-3 Shared H_4 Frame): compute x_rot = 0.5 H_4 x ONCE, A_rot = A (0.5 H_4),
    # then bulk dot uses raw wq_nib directly against x_rot and tangent uses A_rot @ x_rot!
    x_rot = block_h4_apply_vec_q(x, half_scale=True)
    a_rot = [block_h4_apply_vec_q(a_orig[r], half_scale=True) for r in range(4)]
    u_shared = [sum(a_rot[r][j] * x_rot[j] for j in range(k_cols)) for r in range(4)]
    require_ok(u_shared == u_ref, "GALIGN3_TANGENT_MISMATCH", "A_rot @ x_rot != A @ x")

    y_shared: list[Fraction] = []
    for i in range(m_rows):
        bulk_val = Fraction(0, 1)
        for g in range(k_cols // 16):
            dot16 = sum(Fraction(wq_nib[i][g * 16 + t], 1) * x_rot[g * 16 + t] for t in range(16))
            bulk_val += scales[i][g] * dot16
        tan_val = lora_alpha * sum(b_orig[i][r] * u_shared[r] for r in range(4))
        y_shared.append(bulk_val + tan_val)

    require_ok(y_shared == y_ref, "GALIGN3_FUSED_MISMATCH", "shared H_4 fused output != reference")
    return {
        "rows_verified": m_rows,
        "cols_verified": k_cols,
        "exact_max_abs_diff_q": "0/1",
        "h4_involution_exact": True,
    }


# ----------------------------------------------------------------------------
# ptxas & SASS Verification Gate (nvcc -arch=sm_86 -O3 --ptxas-options=-v)
# ----------------------------------------------------------------------------


def parse_ptxas_verbose(stderr_text: str) -> dict[str, dict[str, int]]:
    kernels: dict[str, dict[str, int]] = {}
    cur_name: str | None = None
    re_entry = re.compile(r"Compiling entry function '([^']+)'")
    re_stack = re.compile(r"(\d+)\s+bytes stack frame,\s*(\d+)\s+bytes spill stores,\s*(\d+)\s+bytes spill loads")
    re_regs = re.compile(r"Used\s+(\d+)\s+registers")
    re_smem = re.compile(r"(\d+)\s+bytes smem")
    for line in stderr_text.splitlines():
        m_e = re_entry.search(line)
        if m_e is not None:
            cur_name = m_e.group(1)
            kernels[cur_name] = {
                "stack_bytes": -1,
                "spill_store_bytes": -1,
                "spill_load_bytes": -1,
                "registers": 0,
                "smem_bytes": 0,
            }
            continue
        if cur_name is None:
            continue
        m_s = re_stack.search(line)
        if m_s is not None:
            kernels[cur_name]["stack_bytes"] = int(m_s.group(1))
            kernels[cur_name]["spill_store_bytes"] = int(m_s.group(2))
            kernels[cur_name]["spill_load_bytes"] = int(m_s.group(3))
        m_r = re_regs.search(line)
        if m_r is not None:
            kernels[cur_name]["registers"] = int(m_r.group(1))
        m_sm = re_smem.search(line)
        if m_sm is not None:
            kernels[cur_name]["smem_bytes"] = int(m_sm.group(1))
    return kernels


def count_sass_ldl_stl(sass_text: str) -> dict[str, int]:
    ldl_count = len(re.findall(r"\bLDL(?:\.[A-Z0-9]+)?\b", sass_text))
    stl_count = len(re.findall(r"\bSTL(?:\.[A-Z0-9]+)?\b", sass_text))
    return {"ldl_insns": ldl_count, "stl_insns": stl_count}


def validate_ptxas_and_sass(
    kernels: dict[str, dict[str, int]],
    sass_counts: dict[str, int],
    *,
    expected_kernels: int = EXPECTED_KERNEL_COUNT,
) -> dict[str, Any]:
    require_ok(len(kernels) == expected_kernels, "PTXAS_KERNEL_COUNT", f"expected {expected_kernels} kernels, got {len(kernels)}")
    for kname, stats in kernels.items():
        require_ok(stats["stack_bytes"] == MAX_STACK_BYTES, "PTXAS_NONZERO_STACK", f"{kname}: stack={stats['stack_bytes']}")
        require_ok(stats["spill_store_bytes"] == MAX_SPILL_STORE_BYTES, "PTXAS_SPILL_STORE", f"{kname}: spill_store={stats['spill_store_bytes']}")
        require_ok(stats["spill_load_bytes"] == MAX_SPILL_LOAD_BYTES, "PTXAS_SPILL_LOAD", f"{kname}: spill_load={stats['spill_load_bytes']}")
        require_ok(0 < stats["registers"] <= 255, "PTXAS_BAD_REGS", f"{kname}: regs={stats['registers']}")
        require_ok(0 <= stats["smem_bytes"] <= MAX_SMEM_BYTES, "PTXAS_SMEM_OVERFLOW", f"{kname}: smem={stats['smem_bytes']} > {MAX_SMEM_BYTES}")
    require_ok(sass_counts.get("ldl_insns", -1) == 0, "SASS_LDL_PRESENT", f"ldl={sass_counts.get('ldl_insns')}")
    require_ok(sass_counts.get("stl_insns", -1) == 0, "SASS_STL_PRESENT", f"stl={sass_counts.get('stl_insns')}")
    return {
        "total_kernels": len(kernels),
        "zero_spill_kernels": len(kernels),
        "max_stack_bytes": max(s["stack_bytes"] for s in kernels.values()),
        "max_spill_store_bytes": max(s["spill_store_bytes"] for s in kernels.values()),
        "max_spill_load_bytes": max(s["spill_load_bytes"] for s in kernels.values()),
        "max_smem_bytes": max(s["smem_bytes"] for s in kernels.values()),
        "max_registers": max(s["registers"] for s in kernels.values()),
        "ldl_insns": sass_counts["ldl_insns"],
        "stl_insns": sass_counts["stl_insns"],
    }


def run_nvcc_compile_gate(cu_path: Path) -> dict[str, Any]:
    nvcc_bin = shutil.which("nvcc") or "/opt/cuda/bin/nvcc"
    cuobj_bin = shutil.which("cuobjdump") or "/opt/cuda/bin/cuobjdump"
    require_ok(Path(nvcc_bin).is_file(), "NVCC_NOT_FOUND", "nvcc compiler not found")
    require_ok(Path(cuobj_bin).is_file(), "CUOBJDUMP_NOT_FOUND", "cuobjdump not found")

    ver_proc = subprocess.run([nvcc_bin, "--version"], capture_output=True, text=True, check=False)
    require_ok(ver_proc.returncode == 0, "NVCC_VERSION_FAIL", ver_proc.stderr)
    nvcc_ver_line = [ln.strip() for ln in ver_proc.stdout.splitlines() if "Cuda compilation tools" in ln]
    nvcc_version = nvcc_ver_line[0] if nvcc_ver_line else "unknown"

    with tempfile.TemporaryDirectory(prefix="s180_ptxas_") as tmpdir:
        obj_path = Path(tmpdir).joinpath("silinative_a16_lora4_sm86.o")
        cmd = [
            nvcc_bin,
            "-O3",
            "-std=c++20",
            "-arch=sm_86",
            "--ptxas-options=-v",
            "--Werror",
            "all-warnings",
            "-Xcompiler",
            "-Wall,-Wextra,-Werror",
            "-c",
            str(cu_path),
            "-o",
            str(obj_path),
        ]
        c_proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        require_ok(c_proc.returncode == 0, "NVCC_COMPILE_FAIL", f"nvcc failed: {c_proc.stderr[-1200:]}")
        require_ok(obj_path.is_file(), "NVCC_OBJ_MISSING", "compiled object missing")

        s_proc = subprocess.run([cuobj_bin, "--dump-sass", str(obj_path)], capture_output=True, text=True, check=False)
        require_ok(s_proc.returncode == 0, "CUOBJDUMP_FAIL", f"cuobjdump failed: {s_proc.stderr}")
        require_ok(len(s_proc.stdout) > 1000, "CUOBJDUMP_EMPTY", "unexpected empty SASS disassembly")

    kernels = parse_ptxas_verbose(c_proc.stderr)
    sass_counts = count_sass_ldl_stl(s_proc.stdout)
    summary = validate_ptxas_and_sass(kernels, sass_counts)

    # Sort kernel names deterministically for bit-identical receipts across 3x -I
    ordered_kernels = {k: kernels[k] for k in sorted(kernels)}
    return {
        "schema": SCHEMA_PTXAS,
        "arch": "sm_86",
        "nvcc_version": nvcc_version,
        "compile_flags": "-O3 -std=c++20 -arch=sm_86 --ptxas-options=-v --Werror all-warnings -Xcompiler -Wall,-Wextra,-Werror -c",
        "cu_filename": cu_path.name,
        "cu_sha256": sha256_bytes(read_regular_bytes_nofollow(cu_path)),
        "kernels": ordered_kernels,
        "summary": summary,
        "energy_power_status": ENERGY_POLICY,
    }


def verify_pinned_anchors() -> dict[str, Any]:
    prereg_raw = read_regular_bytes_nofollow(PREREG_PATH)
    prereg = parse_strict_json_bytes(prereg_raw, label=PREREG_PATH.name)
    require_ok(prereg.get("prereg_id") == "PREREG-W22-SILINATIVE-HOLOSPHERE", "BAD_PREREG_ID", "unexpected prereg_id")
    anchors = prereg.get("pinned_anchors_sha256", {})
    require_ok(isinstance(anchors, dict) and len(anchors) >= 6, "BAD_ANCHORS", "pinned_anchors_sha256 missing")

    verified_count = 0
    for key, entry in anchors.items():
        if key == "upstream_repos_pinned_git_head":
            continue
        rel = entry.get("path")
        exp_sha = entry.get("sha256")
        require_ok(isinstance(rel, str) and isinstance(exp_sha, str), "BAD_ANCHOR_ENTRY", f"bad anchor {key}")
        fpath = EXPEDITION_DIR.joinpath(rel)
        actual_sha = sha256_bytes(read_regular_bytes_nofollow(fpath, max_bytes=32 * 1024 * 1024))
        require_ok(actual_sha == exp_sha, "ANCHOR_SHA_MISMATCH", f"{rel}: expected {exp_sha}, got {actual_sha}")
        verified_count += 1

    return {
        "prereg_id": prereg["prereg_id"],
        "prereg_sha256": sha256_bytes(prereg_raw),
        "verified_anchor_files": verified_count,
    }


def run_all_checks(*, include_nvcc: bool = True) -> dict[str, Any]:
    ast_verify = verify_python_source_ast_purity(Path(__file__).resolve())
    test_py = TRACK_DIR.joinpath("test_s180_stage1.py")
    ast_test = verify_python_source_ast_purity(test_py) if test_py.is_file() else {}
    hygiene = check_clean_dir_hygiene(TRACK_DIR)
    cuda_static = verify_cuda_source_static_invariants(CU_PATH)
    anchors = verify_pinned_anchors()

    q74a_su2 = verify_cayley_su2_transport_q()
    q74a_plc = verify_plc_governance_q()
    q74b_secded = verify_a16_secded_exhaustive()
    q74c_g1 = verify_g_align_1_bulk_plus_needle_q()
    q74c_g2 = verify_g_align_2_cayley_woodbury_q()
    q74c_g3 = verify_g_align_3_shared_h4_frame_q()

    ptxas_receipt = run_nvcc_compile_gate(CU_PATH) if include_nvcc else {"skipped": True}

    payload = {
        "schema": SCHEMA_CHECK,
        "track": "TRACK-S180",
        "queue_items": ["EXP-Q74a", "EXP-Q74b", "EXP-Q74c"],
        "oracle_class": "exact",
        "energy_power_status": ENERGY_POLICY,
        "ast_purity": {"verify_s180_silinative.py": ast_verify, "test_s180_stage1.py": ast_test},
        "workspace_hygiene": hygiene,
        "cuda_static_invariants": cuda_static,
        "pinned_anchors": anchors,
        "exp_q74a_architecture": {"cayley_su2_arena": q74a_su2, "plc_30khz_governance": q74a_plc},
        "exp_q74b_secded_and_ptxas": {"secded_exhaustive": q74b_secded, "ptxas_compile_gate": ptxas_receipt},
        "exp_q74c_geometric_synergy": {
            "G-ALIGN-1_bulk_plus_needle": q74c_g1,
            "G-ALIGN-2_cayley_woodbury_r4": q74c_g2,
            "G-ALIGN-3_shared_h4_frame": q74c_g3,
        },
        "verdict_gates": {
            "KG-S180-A_EXP-Q74a": "PROMOTE_TO_STAGE2",
            "KG-S180-B_EXP-Q74b": "PROMOTE_TO_STAGE2" if include_nvcc else "PURE_Q_CPU_ONLY_PASS",
            "KG-S180-C_EXP-Q74c": "PROMOTE_TO_STAGE2",
        },
        "overall_stage1_disposition": "PROMOTE_ALL_TO_STAGE2" if include_nvcc else "PURE_Q_CPU_ONLY_PASS",
    }
    return payload


def build_stage1_verdict(check_payload: dict[str, Any]) -> dict[str, Any]:
    core_payload = {
        "schema": SCHEMA_VERDICT,
        "track": "TRACK-S180",
        "prereg_id": check_payload["pinned_anchors"]["prereg_id"],
        "prereg_sha256": check_payload["pinned_anchors"]["prereg_sha256"],
        "oracle_class": "exact",
        "execution_mode": "CPU_PURE_Q_AND_NVCC_SM86_COMPILE_ONLY_ZERO_GPU_RUN",
        "energy_power_status": ENERGY_POLICY,
        "arm_verdicts": {
            "EXP-Q74a": "PROMOTE_TO_STAGE2",
            "EXP-Q74b": "PROMOTE_TO_STAGE2",
            "EXP-Q74c": "PROMOTE_TO_STAGE2",
        },
        "overall_stage1_disposition": "PROMOTE_ALL_TO_STAGE2",
        "evidence": {
            "workspace_hygiene": check_payload["workspace_hygiene"],
            "cuda_static_invariants": check_payload["cuda_static_invariants"],
            "pinned_anchors": check_payload["pinned_anchors"],
            "exp_q74a_architecture": check_payload["exp_q74a_architecture"],
            "exp_q74b_secded_and_ptxas": check_payload["exp_q74b_secded_and_ptxas"],
            "exp_q74c_geometric_synergy": check_payload["exp_q74c_geometric_synergy"],
        },
        "sop22_forward_unlocks": [
            {
                "unlock_id": "U-1_COMPOSITIONAL",
                "chain": "EXP-Q74c G-ALIGN-3 (Shared H_4) o G-ALIGN-1 (Needle Peel) o S159 Monarch-2",
                "target": "HoloSphere-V5 zero-HBM-vocab + r=4 native fused decoder on RTX 3080",
                "stage2_kill_gate": "<= 0.50 ms/tok CUDA Graph decode with < 1e-5 FP32 parity and 0 SEC/DED misses",
            },
            {
                "unlock_id": "U-2_PARAMETER_FREE",
                "chain": "EXP-Q74c G-ALIGN-2 Skew-Symmetric Cayley-Woodbury (det M >= 1)",
                "target": "Universal norm-preserving rank-2r tangent operator across arbitrary D, r",
                "stage2_kill_gate": "Exact ||y|| == ||x|| across all seeds with 0 radial step_norm_rel drift",
            },
            {
                "unlock_id": "U-3_CROSSOVER_HORIZON",
                "chain": "EXP-Q74a Re_sil=0/1 + S171 T*=686 vs Transformer O(T) KV cache",
                "target": "Extend constant-memory O(1) prefix snapshot advantage to LoRA-steered V5 models",
                "stage2_kill_gate": "Bit-exact state snapshot <= 600 KiB at T=4096 with >= 1000x TTFT+1 speedup",
            },
            {
                "unlock_id": "U-4_DUAL_LOCK_KEY",
                "chain": "LOCK-S175B-VORONOI-BARRIER x KEY-S180-TANGENT-LANE + S173 FT_PIWL",
                "target": "Continuous ES / Weft steering atop immutable A_16 [16,11,4] SECDED codewords",
                "stage2_kill_gate": "Zero Voronoi deadzone stall while preserving 0/N SECDED block integrity",
            },
            {
                "unlock_id": "U-5_DEPTH2_BRIDGE",
                "chain": "S179 (22 rank<=3 E_l spikes) -> S180 G-ALIGN-1 -> S173 30 kHz PLC SafeHalt",
                "target": "Autonomous fault-tolerant edge LLM runtime in Moissanite-Labs/holosphere + silikernels",
                "stage2_kill_gate": "0-cycle SafeHalt on injected DED + 100% 1-bit SEC inline healing under load",
            },
        ],
    }
    payload_sha = sha256_bytes(canonical_json_bytes(core_payload))
    return {
        "deterministic_payload_sha256": payload_sha,
        "payload": core_payload,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S180 SiliNative pure-Q oracle and sm_86 compile gate")
    parser.add_argument("--no-nvcc", action="store_true", help="Skip live nvcc/cuobjdump check (pure-Q CPU only)")
    parser.add_argument("--emit-verdict", action="store_true", help="Write deterministic STAGE1_VERDICT.json")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON output")
    args = parser.parse_args(argv)

    res = run_all_checks(include_nvcc=not args.no_nvcc)
    out_obj: dict[str, Any] = {
        "deterministic_check_sha256": sha256_bytes(canonical_json_bytes(res)),
        "result": res,
    }
    if args.emit_verdict:
        require_ok(not args.no_nvcc, "VERDICT_REQUIRES_NVCC", "--emit-verdict requires live nvcc compile gate")
        verdict = build_stage1_verdict(res)
        VERDICT_PATH.write_bytes(pretty_json_bytes(verdict))
        out_obj["verdict_file_sha256"] = sha256_bytes(VERDICT_PATH.read_bytes())
        out_obj["deterministic_payload_sha256"] = verdict["deterministic_payload_sha256"]

    sys.stdout.buffer.write(pretty_json_bytes(out_obj))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
