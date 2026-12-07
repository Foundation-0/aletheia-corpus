#!/usr/bin/env python3
"""Pure-Q / Pure-Z Fail-Closed Verifier for Track S156b (EXP-Q39b: +512 B Bias + 2-Stage Monarch-16x16).

Zero-float, zero-ast.Div, pure-stdlib, self-bound on-disk verifier enforcing:
  1. Strict canonical-JSON & duplicate-key-free loading with closed key allowlists and
     on-disk SHA-256 bindings for PREREG_S156B.md (9a5551fb...), both .cu files, and both receipts.
  2. Built-in verify_pure_q_ast self-audit banning ast.Div, ast.Pow, float/complex constants,
     float-producing imports/ImportFrom, builtins/getattr/pow escapes, and Fraction(str).
  3. sm_86 ptxas & cuobjdump SASS zero-spill & exact register/barrier/SMEM verification (4/4 kernels).
  4. Pure-Z H_256 involution, FWHT_256 x bent4 Parseval, and 2-stage Monarch-16x16 full-coupling oracle.
  5. Exact pure-Q recomputation of 6-arm x 3-seed UTF-8 BPB means, exact fp16_quant_bpb_diff_q,
     lifts over Track S156 arm2b & arm2b_bias_514B, dense-gap-closed ratio, gates G1/G2, and verdict.
  6. Fail-closed uncontrolled-laptop energy/power telemetry guard (74/74 bad / 50/50 good corpus).
"""

from __future__ import annotations

import argparse
import ast
from collections.abc import Mapping, Sequence as AbcSequence, Set as AbcSet
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple
import unicodedata

SCHEMA_PTXAS = "holosphere.track_s156b.ptxas_zero_spill_receipt.v1"
SCHEMA_RESULTS = "holosphere.track_s156b.bias_monarch2_fwht_results.v1"
SCHEMA_VERIFY = "holosphere.track_s156b.verification_summary.v1"
ENERGY_POLICY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
EXPECTED_PREREG_SHA256 = "9a5551fb96fb28b7d501e3b386a3d8220ebef0637fafcaf88ad837d0abe6c3d4"
EXPECTED_S156_ARM2B_REF_Q = "399633111796751/74411611509180"
EXPECTED_COMPILE_FLAGS = (
    "-O3 -std=c++17 -arch=sm_86 --ptxas-options=-v --shared -Xcompiler -fPIC,-Wall,-Wextra,-Werror"
)

ARM2B_BIAS_SYM = "_ZN10s156b_sm8626s156b_arm2b_bias_514b_sm86EPKfPK6__halfS4_Pf"
ARM5_BIAS_SYM = "_ZN10s156b_sm8627s156b_arm5_bias_2p5kib_sm86EPKfPK7__half2S4_PK6__halfPf"
ARM7_BIAS_SYM = "_ZN10s156b_sm8627s156b_arm7_bias_8p5kib_sm86EPKfPK5uint4PK6__halfPf"
ARM9_MON2_SYM = "_ZN10s156b_sm8637s156b_arm9_monarch2_bias_16p5kib_sm86EPKfPK5uint4S4_PK6__halfPf"

_EXPECTED_KERNEL_SPECS: Dict[str, Tuple[int, int, int]] = {
    ARM2B_BIAS_SYM: (18, 1, 3072),
    ARM5_BIAS_SYM: (22, 1, 3072),
    ARM7_BIAS_SYM: (25, 1, 12288),
    ARM9_MON2_SYM: (26, 1, 20480),
}
_EXPECTED_KERNEL_SYMBOLS: frozenset[str] = frozenset(_EXPECTED_KERNEL_SPECS.keys())

_PTXAS_KEYS: frozenset[str] = frozenset(
    {
        "schema", "energy_power_status", "arch", "nvcc_version", "compile_flags",
        "cu_filename", "cu_sha256", "total_kernels", "zero_spill_kernels",
        "nonzero_spill_kernels", "kernels", "receipt_sha256",
    }
)
_KERNEL_STAT_KEYS: frozenset[str] = frozenset(
    {"stack_bytes", "spill_store_bytes", "spill_load_bytes", "registers", "barriers", "smem_bytes", "ldl_insns", "stl_insns"}
)
_RESULTS_KEYS: frozenset[str] = frozenset(
    {
        "schema", "protocol_id", "prereg_sha256", "s156_arm2b_ref_bpb_q",
        "energy_power_status", "hardware", "source_bindings", "silicon_sm86_bench",
        "utf8_bpb_study", "bpb_summary", "gates", "verdict", "result_sha256",
    }
)
_HARDWARE_KEYS: frozenset[str] = frozenset({"device", "sm", "nvcc_version"})
_SOURCE_BINDINGS_KEYS: frozenset[str] = frozenset(
    {"kernel_cu_filename", "kernel_cu_sha256", "bench_cu_filename", "bench_cu_sha256", "ptxas_receipt_filename", "ptxas_receipt_sha256"}
)
_SILICON_KEYS: frozenset[str] = frozenset(
    {
        "arm2b_bias_fp64_max_err_q", "arm5_bias_fp64_max_err_q",
        "arm7_bias_fp64_max_err_q", "arm9_monarch2_bias_fp64_max_err_q",
        "arm2b_bias_us_per_tok_q", "arm5_bias_us_per_tok_q",
        "arm7_bias_us_per_tok_q", "arm9_monarch2_bias_us_per_tok_q",
    }
)
_STUDY_KEYS: frozenset[str] = frozenset(
    {
        "corpus_manifest_sha256", "train_bin_sha256", "eval_bin_sha256",
        "d_model", "d_ff", "n_heads", "n_layers", "batch_size", "seq_len",
        "steps_per_seed", "tokens_per_seed", "eval_chunks", "eval_bytes",
        "seeds", "h256_ortho_fp64_max_err_q", "arms",
    }
)
_ARM_KEYS: frozenset[str] = frozenset(
    {"head_params", "head_fp16_bytes", "hbm_vocab_table_bytes", "total_params", "mean_eval_bpb_q", "seeds"}
)
_SEED_KEYS: frozenset[str] = frozenset(
    {"seed", "eval_bpb_q", "eval_bpb_bf16_q", "fp16_quant_bpb_diff_q", "eval_tokens", "train_wall_s_q"}
)
_SUMMARY_KEYS: frozenset[str] = frozenset(
    {
        "best_structured_arm", "dense_gap_ref2b_minus_arm4_q", "bias_only_lift_over_ref2b_q",
        "arm5_lift_over_ref2b_q", "arm7_lift_over_ref2b_q", "arm9_lift_over_ref2b_q",
        "best_lift_over_ref2b_q", "best_gap_closed_fraction_q",
        "arm5_lift_over_2b_bias_q", "arm7_lift_over_2b_bias_q", "arm9_lift_over_2b_bias_q",
        "arm5_minus_arm8a_q", "arm7_minus_arm8a_q", "arm9_minus_arm8a_q",
        "best_minus_arm4_dense_q", "arm5_lt_8a_all_seeds", "arm7_lt_2b_bias_all_seeds",
        "arm9_lt_2b_bias_all_seeds", "arm7_lt_8a_all_seeds", "arm9_lt_8a_all_seeds",
    }
)
_GATES_KEYS: frozenset[str] = frozenset({"G1_bpb_bias_and_lowrank_beat", "G2_sm86_zero_spill_latency_parity"})

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_Q_STR_RE = re.compile(r"^-?[0-9]+/[1-9][0-9]*$")
_ALNUM_TOKEN_RE = re.compile(r"[a-z0-9]+")
_CAMEL_BOUNDARY_RE = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")

_FORBIDDEN_AST_MODULES: frozenset[str] = frozenset(
    {"math", "cmath", "decimal", "statistics", "numpy", "scipy", "torch", "operator", "importlib", "builtins"}
)
_FORBIDDEN_AST_NAMES: frozenset[str] = frozenset(
    {"float", "complex", "pow", "__import__", "from_float", "from_decimal", "truediv", "itruediv", "eval", "exec"}
)

_FORBIDDEN_ENERGY_KEYS: frozenset[str] = frozenset(
    {
        "w", "pw", "nw", "uw", "mw", "kw", "gw", "tw",
        "wh", "whr", "whrs", "mwh", "kwh",
        "j", "pj", "nj", "uj", "mj", "kj", "gj", "tj",
        "tdp", "pwr", "watt", "watts", "joule", "joules",
        "millijoule", "millijoules", "energy", "power", "edp",
        "rapl", "nvml", "nvidiasmi", "mah",
    }
)
_FORBIDDEN_COMPACT_KEY_RE = re.compile(
    r"(?:(?:tera|giga|mega|kilo|milli|micro|nano|pico)?(?:watt|joule)"
    r"|power|energy|mjpertok|mjtok|jpertok|ujpertok|kwh|mwh|whpertok|tdp|rapl|nvml|nvidiasmi)"
)
_ENERGY_PFX = r"(?:p|n|u|\u03bc|m|k|g|t|pico|nano|micro|milli|kilo|mega|giga|tera)"
_ENERGY_UNIT = r"(?:watt[^a-z0-9]*hours?|watthours?|watts?|joules?|whrs?|wh|w|j|tdp)"
_ENERGY_SEP = r"[^a-z0-9]*"
_ENERGY_NUM = r"\d[\d.,]*(?:e[+-]?\d+)?"
_FORBIDDEN_ENERGY_VALUE_RE = re.compile(
    "(?:"
    rf"{_ENERGY_NUM}{_ENERGY_SEP}(?:{_ENERGY_PFX}{_ENERGY_SEP})?{_ENERGY_UNIT}(?![a-z0-9])(?!/\s)"
    rf"|(?<![a-z0-9])(?:{_ENERGY_PFX}{_ENERGY_SEP})?{_ENERGY_UNIT}\s*[:=]\s*{_ENERGY_NUM}"
    rf"|(?<![a-z0-9])tdp[^a-z0-9]*{_ENERGY_NUM}"
    rf"|^[^a-z0-9]*(?:{_ENERGY_PFX}{_ENERGY_SEP})?{_ENERGY_UNIT}[^a-z0-9]*$"
    r"|\b(?:joules?|watts?|mj|uj|kwh|wh)\s*(?:per|/)\s*tok(?:en)?s?\b"
    r"|\btok(?:en)?s?\s*(?:per|/)\s*(?:(?:p|n|u|\u03bc|m|k|g|t)?j|joules?|watts?|wh|kwh|mwh)\b"
    r"|\bper\s+(?:(?:p|n|u|\u03bc|m|k|g|t)?(?:watts?|joules?)|w|j)\b"
    r"|\b(?:rapl|nvml|nvidia[^a-z0-9]*smi|mah)\b"
    r"|\b(?:less|lower|reduced|fewer)\s+(?:in\s+)?(?:energy|power)\b"
    r"|\b(?:energy|power)\s+(?:use|usage|reduction|savings?|dropped|consumption)\b"
    ")"
)

_EXPECTED_ARMS: Tuple[str, ...] = (
    "arm2b_bias_514B",
    "arm5_bias_2p5KiB",
    "arm7_bias_8p5KiB",
    "arm9_monarch2_bias_16p5KiB",
    "arm8a_lowrank16_bias_16p9KiB",
    "arm4_dense_bias_262KiB",
)
_EXPECTED_ARM_SPECS: Dict[str, Tuple[int, int, int]] = {
    "arm2b_bias_514B": (257, 514, 0),
    "arm5_bias_2p5KiB": (1280, 2560, 0),
    "arm7_bias_8p5KiB": (4352, 8704, 0),
    "arm9_monarch2_bias_16p5KiB": (8448, 16896, 0),
    "arm8a_lowrank16_bias_16p9KiB": (8448, 16896, 16896),
    "arm4_dense_bias_262KiB": (131329, 262658, 262658),
}


class S156bVerifyError(ValueError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S156bVerifyError(code, message)


def is_strict_int(val: Any) -> bool:
    return type(val) is int


def is_hex64(val: Any) -> bool:
    return type(val) is str and bool(_HEX64_RE.match(val))


def _no_dup_object_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        require_ok(k not in out, "DUPLICATE_JSON_KEY", f"duplicate key: {k!r}")
        out[k] = v
    return out


def _reject_non_finite(token: str) -> Any:
    raise S156bVerifyError("NON_FINITE_JSON", f"non-finite constant: {token!r}")


def load_strict_canonical_json(path: Path) -> Any:
    require_ok(path.is_file(), "MISSING_FILE", path.name)
    raw_bytes = path.read_bytes()
    try:
        parsed = json.loads(raw_bytes.decode("ascii"), object_pairs_hook=_no_dup_object_pairs, parse_constant=_reject_non_finite)
    except S156bVerifyError:
        raise
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise S156bVerifyError("READ_OR_PARSE_ERROR", str(exc)) from exc
    expected_raw = (json.dumps(parsed, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("ascii")
    require_ok(raw_bytes == expected_raw, "RAW_JSON_NOT_CANONICAL", f"non-canonical bytes in {path.name}")
    return parsed


def verify_pure_q_ast(source_text: str) -> None:
    tree = ast.parse(source_text)
    for node in ast.walk(tree):
        require_ok(not isinstance(node, ast.Div), "AST_DIV_FORBIDDEN", "ast.Div forbidden")
        require_ok(not isinstance(node, ast.Pow), "AST_POW_FORBIDDEN", "ast.Pow forbidden")
        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            require_ok(tname != "float" and tname != "complex", "AST_FLOAT_LITERAL", f"literal {tname}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                require_ok(alias.name.split(".", 1)[0] not in _FORBIDDEN_AST_MODULES, "AST_FORBIDDEN_IMPORT", alias.name)
        if isinstance(node, ast.ImportFrom):
            require_ok((node.module or "").split(".", 1)[0] not in _FORBIDDEN_AST_MODULES, "AST_FORBIDDEN_IMPORT", str(node.module))
        if isinstance(node, ast.Name):
            require_ok(node.id not in _FORBIDDEN_AST_NAMES, "AST_FORBIDDEN_NAME", node.id)
        if isinstance(node, ast.Attribute):
            require_ok(node.attr not in _FORBIDDEN_AST_NAMES, "AST_FORBIDDEN_ATTR", node.attr)
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "Fraction":
                require_ok(len(node.args) == 2 and not node.keywords, "AST_FRACTION_ARGS", "Fraction requires 2 int args")
                for arg in node.args:
                    require_ok(not (isinstance(arg, ast.Constant) and type(arg.value) is str), "AST_FRACTION_STR", "Fraction(str) forbidden")
            if isinstance(node.func, ast.Name) and node.func.id == "getattr" and len(node.args) >= 2:
                a1 = node.args[1]
                require_ok(
                    not (isinstance(a1, ast.Constant) and type(a1.value) is str and a1.value in _FORBIDDEN_AST_NAMES),
                    "AST_GETATTR_ESCAPE",
                    "getattr forbidden name",
                )


def canonical_json_bytes(obj: Any) -> bytes:
    try:
        return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")
    except (TypeError, ValueError) as exc:
        raise S156bVerifyError("BAD_JSON", str(exc)) from exc


def canonical_sha256(obj: Any, *, exclude_key: Optional[str] = None) -> str:
    payload = obj if exclude_key is None else {k: v for k, v in obj.items() if k != exclude_key}
    return hashlib.sha256(canonical_json_bytes(payload)).hexdigest()


def sha256_file(path: Path) -> str:
    require_ok(path.is_file(), "MISSING_FILE", path.name)
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            blk = fh.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def format_q(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def parse_q(raw: Any, *, code: str = "BAD_RATIONAL") -> Fraction:
    require_ok(type(raw) is str and bool(_Q_STR_RE.match(raw)), code, f"invalid rational: {raw!r}")
    num_s, den_s = raw.split("/", 1)
    q = Fraction(int(num_s), int(den_s))
    require_ok(format_q(q) == raw, code, f"non-canonical rational: {raw!r}")
    return q


def q_div(a: Fraction, b: Fraction) -> Fraction:
    require_ok(b != Fraction(0, 1), "ZERO_DIV", "division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def q_div_int(q: Fraction, n: int) -> Fraction:
    require_ok(is_strict_int(n) and n > 0, "BAD_DIVISOR", f"n={n!r}")
    return Fraction(q.numerator, q.denominator * n)


def contains_any_float(obj: Any) -> bool:
    if any(base.__name__ == "float" for base in type(obj).__mro__):
        return True
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            if contains_any_float(k) or contains_any_float(v):
                return True
        return False
    if isinstance(obj, (AbcSequence, AbcSet)) and not isinstance(obj, (str, bytes, bytearray)):
        for item in obj:
            if contains_any_float(item):
                return True
    return False


def _strip_nfkd_marks(raw: str) -> str:
    nfkd = unicodedata.normalize("NFKD", unicodedata.normalize("NFKC", raw))
    return "".join(ch for ch in nfkd if unicodedata.category(ch) not in ("Cf", "Mn"))


def _has_non_ascii_letter(norm: str) -> bool:
    return any(not ch.isascii() and ch.isalpha() and ch != "\u03bc" for ch in norm)


def is_forbidden_energy_value(raw: str) -> bool:
    norm = _strip_nfkd_marks(raw).casefold()
    return _has_non_ascii_letter(norm) or bool(_FORBIDDEN_ENERGY_VALUE_RE.search(norm))


def is_forbidden_energy_key_name(raw: str) -> bool:
    cleaned = _strip_nfkd_marks(raw)
    spaced = _CAMEL_BOUNDARY_RE.sub(" ", cleaned).replace("_", " ")
    if is_forbidden_energy_value(spaced):
        return True
    tokens = _ALNUM_TOKEN_RE.findall(spaced.casefold())
    for tok in tokens:
        if tok in _FORBIDDEN_ENERGY_KEYS:
            return True
    return bool(_FORBIDDEN_COMPACT_KEY_RE.search("".join(tokens)))


def has_forbidden_energy_claim(obj: Any, *, _path: Tuple[str, ...] = ()) -> bool:
    if isinstance(obj, str):
        return is_forbidden_energy_value(obj)
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            if isinstance(k, str):
                child = _path + (k,)
                if child == ("energy_power_status",) and v == ENERGY_POLICY_STATUS:
                    continue
                if is_forbidden_energy_key_name(k):
                    return True
                if has_forbidden_energy_claim(v, _path=child):
                    return True
            else:
                if has_forbidden_energy_claim(v, _path=_path):
                    return True
        return False
    if isinstance(obj, (AbcSequence, AbcSet)) and not isinstance(obj, (bytes, bytearray)):
        for item in obj:
            if has_forbidden_energy_claim(item, _path=_path):
                return True
    return False


# ============================================================================
# Pure-Z Algebraic Oracles (H_256 Involution, Bent4 Parseval, 2-Stage Monarch-16)
# ============================================================================

def fwht256_plain_int(u256: Sequence[int]) -> List[int]:
    require_ok(len(u256) == 256, "BAD_FWHT_LEN", f"len={len(u256)}")
    buf = list(u256)
    step = 1
    while step < 256:
        stride = step << 1
        for base in range(0, 256, stride):
            for off in range(step):
                a = buf[base + off]
                b = buf[base + off + step]
                buf[base + off] = a + b
                buf[base + off + step] = a - b
        step = stride
    return buf


def fwht256_bent4_int(u256: Sequence[int]) -> List[int]:
    require_ok(len(u256) == 256, "BAD_FWHT_LEN", f"len={len(u256)}")
    buf: List[int] = [0] * 256
    for idx in range(256):
        w = idx >> 5
        lane = idx & 31
        src_w = w ^ (lane & 7)
        src_idx = (src_w << 5) | lane
        b4 = ((lane & 3) & ((lane >> 2) & 3)).bit_count() & 1
        val = u256[src_idx]
        buf[idx] = -val if b4 else val
    return fwht256_plain_int(buf)


def monarch2_all_ones_reach_int(u256: Sequence[int]) -> List[int]:
    """Exact pure-Z 2-stage Monarch-16x16 (B2 P B1 P) with all-ones 16x16 blocks -> dense rank-1 global sum."""
    require_ok(len(u256) == 256, "BAD_MONARCH_LEN", f"len={len(u256)}")
    z3 = [0] * 256
    for g in range(16):
        s_g = sum(u256[(c << 4) + g] for c in range(16))
        for r in range(16):
            z3[(g << 4) + r] = s_g
    z5 = [0] * 256
    for g in range(16):
        s_g = sum(z3[(c << 4) + g] for c in range(16))
        for r in range(16):
            z5[(g << 4) + r] = s_g
    return z5


def verify_monarch2_and_fwht_oracle(
    *,
    h256_fn: Any = fwht256_plain_int,
    bent4_fn: Any = fwht256_bent4_int,
    mon2_fn: Any = monarch2_all_ones_reach_int,
) -> Dict[str, Any]:
    u = [((i * 19 + 3) % 11) - 5 for i in range(256)]
    h1 = h256_fn(u)
    h2 = h256_fn(h1)
    require_ok(all(h2[i] == 256 * u[i] for i in range(256)), "ORACLE_H256_INVOL", "H_256^2 != 256*I")

    yb = bent4_fn(u)
    eu = sum(x * x for x in u)
    ey = sum(y * y for y in yb)
    require_ok(ey == 256 * eu, "ORACLE_BENT4_PARSEVAL", "Parseval mismatch")

    # 2-stage Monarch-16x16 full connectivity proof: 1-hot e_0 reaches ALL 256 outputs with weight 1!
    e0 = [1 if i == 0 else 0 for i in range(256)]
    reach = mon2_fn(e0)
    require_ok(all(v == 1 for v in reach), "ORACLE_MONARCH2_CONNECT", "2-stage Monarch must connect e_0 to all 256 outputs")
    return {
        "h256_involution_verified": True,
        "bent4_parseval_input_l2_sq": eu,
        "bent4_parseval_output_l2_sq": ey,
        "monarch2_full_reach_count": sum(reach),
        "monarch2_bias_param_count": 8448,
        "monarch2_bias_fp16_bytes": 16896,
    }


# ============================================================================
# Self-Bound On-Disk Receipt Verifier (PTXAS + Live Results + Law-4 Re-Grading)
# ============================================================================

def verify_ptxas_receipt(ptx: Any, *, expected_cu_sha: Optional[str] = None) -> Dict[str, Any]:
    require_ok(type(ptx) is dict, "PTXAS_TYPE", "ptxas receipt must be dict")
    require_ok(ptx.get("schema") == SCHEMA_PTXAS, "PTXAS_SCHEMA", "bad ptxas schema")
    require_ok(
        ptx.get("energy_power_status") == ENERGY_POLICY_STATUS and not has_forbidden_energy_claim(ptx),
        "PTXAS_ENERGY_POLICY",
        "ptxas receipt violates energy policy",
    )
    require_ok(not contains_any_float(ptx), "PTXAS_FLOAT_FORBIDDEN", "ptxas receipt contains float")
    require_ok(frozenset(ptx.keys()) == _PTXAS_KEYS, "PTXAS_KEYS", "unexpected or missing ptxas keys")
    rsha = ptx["receipt_sha256"]
    require_ok(is_hex64(rsha), "PTXAS_SHA_FORMAT", "bad receipt_sha256")
    require_ok(canonical_sha256(ptx, exclude_key="receipt_sha256") == rsha, "PTXAS_SHA_MISMATCH", "sha mismatch")
    require_ok(ptx["arch"] == "sm_86", "PTXAS_ARCH", "arch != sm_86")
    require_ok(ptx["compile_flags"] == EXPECTED_COMPILE_FLAGS, "PTXAS_FLAGS", "compile_flags mismatch")
    cu_sha = ptx["cu_sha256"]
    require_ok(is_hex64(cu_sha), "PTXAS_CU_SHA", "bad cu_sha256")
    if expected_cu_sha is not None:
        require_ok(cu_sha == expected_cu_sha, "PTXAS_CU_SHA_DISK", "cu_sha256 mismatch vs disk")

    kernels = ptx["kernels"]
    require_ok(type(kernels) is dict and len(kernels) == 4, "PTXAS_KERNELS", "expected 4 kernels")
    require_ok(frozenset(kernels.keys()) == _EXPECTED_KERNEL_SYMBOLS, "PTXAS_REQUIRED_SYMBOLS", "kernel symbols mismatch")
    nonzero = 0
    for name, st in kernels.items():
        require_ok(type(st) is dict and frozenset(st.keys()) == _KERNEL_STAT_KEYS, "PTXAS_KSTAT", name)
        for field in _KERNEL_STAT_KEYS:
            require_ok(is_strict_int(st[field]) and st[field] >= 0, "PTXAS_FIELD_TYPE", f"{name}.{field}")
        if (
            st["stack_bytes"] != 0
            or st["spill_store_bytes"] != 0
            or st["spill_load_bytes"] != 0
            or st["ldl_insns"] != 0
            or st["stl_insns"] != 0
            or st["registers"] <= 0
        ):
            nonzero += 1
        exp_regs, exp_bar, exp_smem = _EXPECTED_KERNEL_SPECS[name]
        require_ok(
            st["registers"] == exp_regs and st["barriers"] == exp_bar and st["smem_bytes"] == exp_smem,
            "PTXAS_KERNEL_SPEC",
            f"unexpected spec for {name}",
        )
    require_ok(
        ptx["total_kernels"] == 4
        and ptx["zero_spill_kernels"] == 4
        and ptx["nonzero_spill_kernels"] == 0
        and nonzero == 0,
        "PTXAS_SPILL_FAIL",
        f"nonzero_spills={nonzero}",
    )
    return ptx


def verify_results_receipt(
    res: Any,
    ptx: Dict[str, Any],
    *,
    expected_prereg_sha: Optional[str] = None,
    expected_bench_cu_sha: Optional[str] = None,
) -> Dict[str, Any]:
    require_ok(type(res) is dict, "RESULTS_TYPE", "results must be dict")
    require_ok(res.get("schema") == SCHEMA_RESULTS, "RESULTS_SCHEMA", "bad results schema")
    require_ok(
        res.get("energy_power_status") == ENERGY_POLICY_STATUS and not has_forbidden_energy_claim(res),
        "RESULTS_ENERGY_POLICY",
        "results violates energy policy",
    )
    require_ok(not contains_any_float(res), "RESULTS_FLOAT_FORBIDDEN", "results contains float")
    require_ok(frozenset(res.keys()) == _RESULTS_KEYS, "RESULTS_KEYS", "unexpected or missing results keys")

    rsha = res["result_sha256"]
    require_ok(is_hex64(rsha), "RESULTS_SHA_FORMAT", "bad result_sha256")
    require_ok(canonical_sha256(res, exclude_key="result_sha256") == rsha, "RESULTS_SHA_MISMATCH", "sha mismatch")

    prereg_sha = res["prereg_sha256"]
    require_ok(prereg_sha == EXPECTED_PREREG_SHA256, "RESULTS_PREREG_SHA", "prereg sha mismatch")
    if expected_prereg_sha is not None:
        require_ok(prereg_sha == expected_prereg_sha, "RESULTS_PREREG_DISK", "prereg disk mismatch")

    require_ok(res["s156_arm2b_ref_bpb_q"] == EXPECTED_S156_ARM2B_REF_Q, "RESULTS_REF2B", "bad S156 arm2b ref")
    ref_2b_nobias = parse_q(res["s156_arm2b_ref_bpb_q"], code="RESULTS_REF2B")

    hw = res["hardware"]
    require_ok(type(hw) is dict and frozenset(hw.keys()) == _HARDWARE_KEYS, "RESULTS_HARDWARE", "bad hardware")
    sb = res["source_bindings"]
    require_ok(type(sb) is dict and frozenset(sb.keys()) == _SOURCE_BINDINGS_KEYS, "RESULTS_BINDINGS", "bad bindings")
    require_ok(sb["kernel_cu_sha256"] == ptx["cu_sha256"], "RESULTS_CU_BIND", "kernel cu sha mismatch")
    require_ok(sb["ptxas_receipt_sha256"] == ptx["receipt_sha256"], "RESULTS_PTX_BIND", "ptxas sha mismatch")
    require_ok(is_hex64(sb["bench_cu_sha256"]), "RESULTS_BENCH_SHA", "bad bench_cu_sha256")
    if expected_bench_cu_sha is not None:
        require_ok(sb["bench_cu_sha256"] == expected_bench_cu_sha, "RESULTS_BENCH_DISK", "bench cu disk mismatch")

    sil = res["silicon_sm86_bench"]
    require_ok(type(sil) is dict and frozenset(sil.keys()) == _SILICON_KEYS, "RESULTS_SILICON", "bad silicon block")
    err_2b = parse_q(sil["arm2b_bias_fp64_max_err_q"], code="RESULTS_SIL_Q")
    err_5 = parse_q(sil["arm5_bias_fp64_max_err_q"], code="RESULTS_SIL_Q")
    err_7 = parse_q(sil["arm7_bias_fp64_max_err_q"], code="RESULTS_SIL_Q")
    err_9 = parse_q(sil["arm9_monarch2_bias_fp64_max_err_q"], code="RESULTS_SIL_Q")
    us_2b = parse_q(sil["arm2b_bias_us_per_tok_q"], code="RESULTS_SIL_Q")
    us_5 = parse_q(sil["arm5_bias_us_per_tok_q"], code="RESULTS_SIL_Q")
    us_7 = parse_q(sil["arm7_bias_us_per_tok_q"], code="RESULTS_SIL_Q")
    us_9 = parse_q(sil["arm9_monarch2_bias_us_per_tok_q"], code="RESULTS_SIL_Q")
    require_ok(
        err_2b >= Fraction(0, 1) and err_5 >= Fraction(0, 1) and err_7 >= Fraction(0, 1) and err_9 >= Fraction(0, 1)
        and us_2b > Fraction(0, 1) and us_5 > Fraction(0, 1) and us_7 > Fraction(0, 1) and us_9 > Fraction(0, 1),
        "RESULTS_SIL_POS",
        "parity must be >= 0 and latency > 0",
    )

    study = res["utf8_bpb_study"]
    require_ok(type(study) is dict and frozenset(study.keys()) == _STUDY_KEYS, "RESULTS_STUDY", "bad study block")
    h256_err = parse_q(study["h256_ortho_fp64_max_err_q"], code="RESULTS_ORTHO_Q")
    require_ok(Fraction(0, 1) <= h256_err <= Fraction(1, 100000000000), "RESULTS_H256_ORTHO", f"err={h256_err}")

    arms = study["arms"]
    require_ok(type(arms) is dict and tuple(sorted(arms.keys())) == tuple(sorted(_EXPECTED_ARMS)), "RESULTS_ARMS", "bad arms")

    arm_means: Dict[str, Fraction] = {}
    arm_seeds: Dict[str, List[Fraction]] = {}
    for arm_name in _EXPECTED_ARMS:
        entry = arms[arm_name]
        require_ok(type(entry) is dict and frozenset(entry.keys()) == _ARM_KEYS, "RESULTS_ARM_TYPE", arm_name)
        exp_p, exp_b, exp_hbm = _EXPECTED_ARM_SPECS[arm_name]
        require_ok(
            entry["head_params"] == exp_p
            and entry["head_fp16_bytes"] == exp_b
            and entry["hbm_vocab_table_bytes"] == exp_hbm,
            "RESULTS_ARM_SPEC",
            arm_name,
        )
        slist = entry["seeds"]
        require_ok(type(slist) is list and len(slist) == 3, "RESULTS_ARM_SEEDS", arm_name)
        vals: List[Fraction] = []
        for row in slist:
            require_ok(
                type(row) is dict and frozenset(row.keys()) == _SEED_KEYS and is_strict_int(row["seed"]),
                "RESULTS_SEED_ROW",
                arm_name,
            )
            v_fp16 = parse_q(row["eval_bpb_q"], code="RESULTS_SEED_BPB")
            v_bf16 = parse_q(row["eval_bpb_bf16_q"], code="RESULTS_SEED_BPB")
            qdiff = parse_q(row["fp16_quant_bpb_diff_q"], code="RESULTS_SEED_BPB")
            require_ok(v_fp16 > Fraction(0, 1) and v_bf16 > Fraction(0, 1), "RESULTS_SEED_BPB_POS", arm_name)
            require_ok(qdiff == abs(v_fp16 - v_bf16), "RESULTS_SEED_QDIFF", arm_name)
            vals.append(v_fp16)
        calc_mean = q_div_int(sum(vals, Fraction(0, 1)), len(vals))
        stored_mean = parse_q(entry["mean_eval_bpb_q"], code="RESULTS_MEAN_BPB")
        require_ok(stored_mean == calc_mean, "RESULTS_MEAN_MISMATCH", arm_name)
        arm_means[arm_name] = calc_mean
        arm_seeds[arm_name] = vals

    bs = res["bpb_summary"]
    require_ok(type(bs) is dict and frozenset(bs.keys()) == _SUMMARY_KEYS, "RESULTS_SUMMARY", "bad bpb_summary")
    m_2bb = arm_means["arm2b_bias_514B"]
    m_5 = arm_means["arm5_bias_2p5KiB"]
    m_7 = arm_means["arm7_bias_8p5KiB"]
    m_9 = arm_means["arm9_monarch2_bias_16p5KiB"]
    m_8a = arm_means["arm8a_lowrank16_bias_16p9KiB"]
    m_4 = arm_means["arm4_dense_bias_262KiB"]

    best_arm = "arm9_monarch2_bias_16p5KiB" if m_9 < m_7 else "arm7_bias_8p5KiB"
    m_best = m_9 if best_arm == "arm9_monarch2_bias_16p5KiB" else m_7
    dense_gap = ref_2b_nobias - m_4
    require_ok(dense_gap > Fraction(0, 1), "RESULTS_DENSE_GAP", "dense gap must be > 0")
    best_lift_ref = ref_2b_nobias - m_best
    gap_closed = q_div(best_lift_ref, dense_gap)

    require_ok(bs["best_structured_arm"] == best_arm, "RESULTS_BEST_ARM", "best_structured_arm mismatch")
    require_ok(parse_q(bs["dense_gap_ref2b_minus_arm4_q"]) == dense_gap, "RESULTS_GAP_Q", "dense_gap mismatch")
    require_ok(parse_q(bs["bias_only_lift_over_ref2b_q"]) == ref_2b_nobias - m_2bb, "RESULTS_BLIFT_Q", "bias lift mismatch")
    require_ok(parse_q(bs["arm5_lift_over_ref2b_q"]) == ref_2b_nobias - m_5, "RESULTS_L5R_Q", "l5r mismatch")
    require_ok(parse_q(bs["arm7_lift_over_ref2b_q"]) == ref_2b_nobias - m_7, "RESULTS_L7R_Q", "l7r mismatch")
    require_ok(parse_q(bs["arm9_lift_over_ref2b_q"]) == ref_2b_nobias - m_9, "RESULTS_L9R_Q", "l9r mismatch")
    require_ok(parse_q(bs["best_lift_over_ref2b_q"]) == best_lift_ref, "RESULTS_LBR_Q", "lbr mismatch")
    require_ok(parse_q(bs["best_gap_closed_fraction_q"]) == gap_closed, "RESULTS_GAPC_Q", "gap closed mismatch")
    require_ok(parse_q(bs["arm5_lift_over_2b_bias_q"]) == m_2bb - m_5, "RESULTS_L5B_Q", "l5b mismatch")
    require_ok(parse_q(bs["arm7_lift_over_2b_bias_q"]) == m_2bb - m_7, "RESULTS_L7B_Q", "l7b mismatch")
    require_ok(parse_q(bs["arm9_lift_over_2b_bias_q"]) == m_2bb - m_9, "RESULTS_L9B_Q", "l9b mismatch")
    require_ok(parse_q(bs["arm5_minus_arm8a_q"]) == m_5 - m_8a, "RESULTS_M58A_Q", "m5-m8a mismatch")
    require_ok(parse_q(bs["arm7_minus_arm8a_q"]) == m_7 - m_8a, "RESULTS_M78A_Q", "m7-m8a mismatch")
    require_ok(parse_q(bs["arm9_minus_arm8a_q"]) == m_9 - m_8a, "RESULTS_M98A_Q", "m9-m8a mismatch")
    require_ok(parse_q(bs["best_minus_arm4_dense_q"]) == m_best - m_4, "RESULTS_MB4_Q", "mb-m4 mismatch")

    a5_lt_8a = all(x < y for x, y in zip(arm_seeds["arm5_bias_2p5KiB"], arm_seeds["arm8a_lowrank16_bias_16p9KiB"]))
    a7_lt_2bb = all(x < y for x, y in zip(arm_seeds["arm7_bias_8p5KiB"], arm_seeds["arm2b_bias_514B"]))
    a9_lt_2bb = all(x < y for x, y in zip(arm_seeds["arm9_monarch2_bias_16p5KiB"], arm_seeds["arm2b_bias_514B"]))
    a7_lt_8a = all(x < y for x, y in zip(arm_seeds["arm7_bias_8p5KiB"], arm_seeds["arm8a_lowrank16_bias_16p9KiB"]))
    a9_lt_8a = all(x < y for x, y in zip(arm_seeds["arm9_monarch2_bias_16p5KiB"], arm_seeds["arm8a_lowrank16_bias_16p9KiB"]))
    require_ok(
        bs["arm5_lt_8a_all_seeds"] is a5_lt_8a
        and bs["arm7_lt_2b_bias_all_seeds"] is a7_lt_2bb
        and bs["arm9_lt_2b_bias_all_seeds"] is a9_lt_2bb
        and bs["arm7_lt_8a_all_seeds"] is a7_lt_8a
        and bs["arm9_lt_8a_all_seeds"] is a9_lt_8a,
        "RESULTS_FLAGS_MISMATCH",
        "per-seed flags mismatch",
    )

    a7_g1 = (ref_2b_nobias - m_7 >= Fraction(6, 5)) and (m_2bb - m_7 >= Fraction(2, 5)) and a7_lt_2bb and (m_7 < m_8a) and a7_lt_8a
    a9_g1 = (ref_2b_nobias - m_9 >= Fraction(6, 5)) and (m_2bb - m_9 >= Fraction(2, 5)) and a9_lt_2bb and (m_9 < m_8a) and a9_lt_8a
    g1_calc = a7_g1 or a9_g1
    win_us = us_9 if best_arm == "arm9_monarch2_bias_16p5KiB" else us_7
    g2_calc = (
        ptx["nonzero_spill_kernels"] == 0
        and ptx["total_kernels"] == 4
        and err_2b < Fraction(1, 100000)
        and err_5 < Fraction(1, 100000)
        and err_7 < Fraction(1, 100000)
        and err_9 < Fraction(1, 100000)
        and win_us <= Fraction(3, 1)
    )
    gates = res["gates"]
    require_ok(
        type(gates) is dict
        and frozenset(gates.keys()) == _GATES_KEYS
        and gates["G1_bpb_bias_and_lowrank_beat"] is g1_calc
        and gates["G2_sm86_zero_spill_latency_parity"] is g2_calc,
        "RESULTS_GATES_MISMATCH",
        "recomputed gates mismatch",
    )
    best_lt_2bb = a9_lt_2bb if best_arm == "arm9_monarch2_bias_16p5KiB" else a7_lt_2bb
    if g1_calc and g2_calc:
        expected_verdict = "CONFIRMED"
    elif (g1_calc and not g2_calc) or (not g1_calc and g2_calc and best_lt_2bb):
        expected_verdict = "PARTIAL"
    else:
        expected_verdict = "FALSIFIED"
    require_ok(res["verdict"] == expected_verdict, "RESULTS_VERDICT_MISMATCH", f"expected={expected_verdict}")
    return res


def verify_on_disk(track_dir: Path) -> Dict[str, Any]:
    verify_pure_q_ast(Path(__file__).resolve().read_text(encoding="utf-8"))
    prereg_path = track_dir.joinpath("PREREG_S156B.md")
    kernel_cu = track_dir.joinpath("s156b_bias_monarch2_heads_sm86.cu")
    bench_cu = track_dir.joinpath("s156b_live_gpu_bench.cu")
    ptx_path = track_dir.joinpath("ptxas_s156b_zero_spill_receipt.json")
    res_path = track_dir.joinpath("s156b_bias_monarch2_fwht_results.json")

    prereg_sha = sha256_file(prereg_path)
    kernel_sha = sha256_file(kernel_cu)
    bench_sha = sha256_file(bench_cu)
    ptx = load_strict_canonical_json(ptx_path)
    res = load_strict_canonical_json(res_path)

    verify_ptxas_receipt(ptx, expected_cu_sha=kernel_sha)
    verify_results_receipt(res, ptx, expected_prereg_sha=prereg_sha, expected_bench_cu_sha=bench_sha)
    mon_oracle = verify_monarch2_and_fwht_oracle()

    summary: Dict[str, Any] = {
        "schema": SCHEMA_VERIFY,
        "energy_power_status": ENERGY_POLICY_STATUS,
        "status": "PASS",
        "verdict": res["verdict"],
        "gates": res["gates"],
        "prereg_sha256": prereg_sha,
        "ptxas_file_sha256": sha256_file(ptx_path),
        "results_file_sha256": sha256_file(res_path),
        "ptxas_receipt_sha256": ptx["receipt_sha256"],
        "result_sha256": res["result_sha256"],
        "monarch2_fwht_oracle": mon_oracle,
    }
    summary["summary_sha256"] = canonical_sha256(summary)
    return summary


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Pure-Q / Pure-Z Verifier for Track S156b")
    parser.add_argument("--check", action="store_true", help="Verify on-disk receipts and oracles")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON summary")
    parser.add_argument("--track-dir", type=str, default=None, help="Override track directory")
    args = parser.parse_args(argv)

    tdir = Path(args.track_dir) if args.track_dir is not None else Path(__file__).resolve().parent
    try:
        summary = verify_on_disk(tdir)
    except S156bVerifyError as exc:
        sys.stderr.write(json.dumps({"status": "ERROR", "code": exc.code, "message": exc.message}, sort_keys=True) + "\n")
        return 2

    if args.json:
        sys.stdout.write(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    else:
        sys.stdout.write(f"PASS {summary['verdict']} result_sha256={summary['result_sha256']}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
