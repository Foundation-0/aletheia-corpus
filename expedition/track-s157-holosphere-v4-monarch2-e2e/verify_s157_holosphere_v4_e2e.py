#!/usr/bin/env python3
"""Pure-Q / Pure-Z Fail-Closed Verifier for Track S157 (EXP-Q40): HoloSphere-V4 Monarch-2 E2E Showdown.

Zero-float, zero-ast.Div, pure-stdlib, self-bound on-disk verifier enforcing:
  1. Strict canonical-JSON, duplicate-key refusal, non-finite refusal, closed nested key
     allowlists, and on-disk SHA-256 bindings for PREREG_S157.md, both CUDA files, and both JSONs.
  2. Built-in pure-Q AST self-audit blocking ast.Div, ast.Pow, ast.Assert, float/complex
     literals, forbidden imports/relative/wildcard imports, dunder float escapes, and str Fraction.
  3. Exact sm_86 ptxas & cuobjdump SASS zero-spill verification (2/2 kernels, 55 regs, 0 B spills,
     0 LDL/STL, exact ATOMG.E.CAS.STRONG.SYS / RED.E.OR.STRONG.SYS / ATOMS counts).
  4. Pure-Z algebraic oracles: H_256 involution, FWHT_256 x bent4 Parseval, 1-stage (16/256) vs
     2-stage (256/256) Monarch reachability, and [16,11,4] SECDED 16/16 SEC heal.
  5. Exact pure-Q recomputation of fused 1L/4L throughput (1e6 / us), 4-arm x 3-seed x 3-context
     (T=512, T=2048, T=8192) BPB means, FP16 quant deltas, lifts, dense gap closure, gates G1/G2,
     verdict (--require-verdict), and 83/83 bad / 50/50 good uncontrolled-laptop energy guard.

SPDX-License-Identifier: Apache-2.0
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

SCHEMA_PTXAS = "holosphere.track_s157.ptxas_zero_spill_receipt.v1"
SCHEMA_RESULTS = "holosphere.track_s157.holosphere_v4_e2e_results.v1"
SCHEMA_VERIFY = "holosphere.track_s157.verification_summary.v1"
ENERGY_POLICY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
EXPECTED_COMPILE_FLAGS = (
    "-O3 -std=c++17 -arch=sm_86 --ptxas-options=-v --Werror all-warnings "
    "--shared -Xcompiler -fPIC,-Wall,-Wextra,-Werror"
)

PREREG_FILENAME = "PREREG_S157.md"
KERNEL_CU_FILENAME = "s157_holosphere_v4_e2e_sm86.cu"
BENCH_CU_FILENAME = "s157_holosphere_v4_live_bench.cu"
PTXAS_FILENAME = "ptxas_s157_zero_spill_receipt.json"
RESULTS_FILENAME = "s157_holosphere_v4_e2e_results.json"

V3_E2E_SYMBOL = (
    "_ZN18s157_holosphere_v434holosphere_v3_e2e_scalar_fwht_sm86E"
    "PKhPK5uint4PKfPK6float3S4_S4_PK6__halfPKjP6float4PfSH_PhSH_PjSJ_SJ_ffii"
)
V4_E2E_SYMBOL = (
    "_ZN18s157_holosphere_v441holosphere_v4_e2e_monarch2_bias_fwht_sm86E"
    "PKhPK5uint4PKfPK6float3S4_S4_S4_S4_PK6__halfPKjP6float4PfSH_PhSH_PjSJ_SJ_ffii"
)

# Exact expected (registers, barriers, smem_bytes, atom_cas_sys_insns, red_or_sys_insns, atoms_smem_insns)
_EXPECTED_KERNEL_SPECS: Dict[str, Tuple[int, int, int, int, int, int]] = {
    V3_E2E_SYMBOL: (55, 1, 14004, 1, 1, 3),
    V4_E2E_SYMBOL: (55, 1, 26292, 1, 1, 3),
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
    {
        "stack_bytes", "spill_store_bytes", "spill_load_bytes",
        "registers", "barriers", "smem_bytes",
        "ldl_insns", "stl_insns", "atom_cas_sys_insns", "red_or_sys_insns", "atoms_smem_insns",
    }
)
_RESULTS_KEYS: frozenset[str] = frozenset(
    {
        "schema", "protocol_id", "prereg_sha256", "energy_power_status",
        "hardware", "source_bindings", "silicon_e2e_bench",
        "e2e_bpb_study", "context_summary", "gates", "verdict", "result_sha256",
    }
)
_HARDWARE_KEYS: frozenset[str] = frozenset({"device", "sm", "nvcc_version"})
_SOURCE_BINDINGS_KEYS: frozenset[str] = frozenset(
    {
        "kernel_cu_filename", "kernel_cu_sha256", "bench_cu_filename", "bench_cu_sha256",
        "ptxas_receipt_filename", "ptxas_receipt_sha256",
    }
)
_SILICON_KEYS: frozenset[str] = frozenset(
    {
        "clean_packed_u32", "clean_sys_atomics",
        "v3_1l_fp64_max_err_q", "v4_1l_fp64_max_err_q", "v4_4l_fp64_max_err_q",
        "v4_sec16_packed_u32", "v4_sec16_sys_atomics",
        "v4_sec16_hidden_max_abs_err_q", "v4_sec16_logits_max_abs_err_q",
        "v3_scalar_1l_us_per_tok_q", "v4_monarch2_1l_us_per_tok_q", "v4_monarch2_1l_tok_per_s_q",
        "v3_scalar_4l_us_per_tok_q", "v4_monarch2_4l_us_per_tok_q", "v4_monarch2_4l_tok_per_s_q",
    }
)
_STUDY_KEYS: frozenset[str] = frozenset(
    {
        "corpus_manifest_sha256", "train_bin_sha256", "eval_bin_sha256",
        "d_model", "d_ff", "n_heads", "n_layers", "rope_base",
        "batch_size", "train_seq_len", "steps_per_seed", "tokens_per_seed",
        "eval_contexts", "seeds", "h256_ortho_fp64_max_err_q", "arms",
    }
)
_ARM_KEYS: frozenset[str] = frozenset(
    {
        "head_params", "head_fp16_bytes", "hbm_input_vocab_bytes", "hbm_output_vocab_bytes",
        "total_params", "mean_eval_bpb_by_ctx_q", "seeds",
    }
)
_SEED_KEYS: frozenset[str] = frozenset({"seed", "train_wall_s_q", "contexts"})
_CTX_EVAL_KEYS: frozenset[str] = frozenset({"eval_bpb_q", "eval_bpb_bf16_q", "fp16_quant_bpb_diff_q", "eval_tokens"})
_CTX_SUMMARY_KEYS: frozenset[str] = frozenset(
    {
        "v4_lift_over_scalar_q", "v4_lift_over_lowrank16_q", "v4_minus_dense_q",
        "dense_gap_scalar_minus_dense_q", "v4_gap_closed_fraction_q",
        "v4_lt_scalar_all_seeds", "v4_lt_lowrank16_all_seeds",
    }
)
_GATES_KEYS: frozenset[str] = frozenset(
    {"G1_e2e_multicontext_quality", "G2_fused_sm86_zero_spill_and_latency"}
)

_EXPECTED_ARMS: Tuple[str, ...] = (
    "V3_ScalarFWHT",
    "V4_Monarch2BiasFWHT",
    "V3_LowRank16Bias",
    "V3_DenseHead",
)
# (head_params, head_fp16_bytes, hbm_input_vocab_bytes, hbm_output_vocab_bytes)
_EXPECTED_HEAD_SPECS: Dict[str, Tuple[int, int, int, int]] = {
    "V3_ScalarFWHT": (1, 2, 0, 0),
    "V4_Monarch2BiasFWHT": (8448, 16896, 0, 0),
    "V3_LowRank16Bias": (8448, 16896, 0, 16896),
    "V3_DenseHead": (131329, 262658, 0, 262658),
}
_EXPECTED_CONTEXTS: Tuple[str, ...] = ("T512", "T2048", "T8192")
_EXPECTED_CTX_META: List[Dict[str, int]] = [
    {"seq_len": 512, "chunks": 128, "eval_bytes": 65536},
    {"seq_len": 2048, "chunks": 32, "eval_bytes": 65536},
    {"seq_len": 8192, "chunks": 8, "eval_bytes": 65536},
]

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_Q_STR_RE = re.compile(r"^-?[0-9]+/[1-9][0-9]*$")
_ALNUM_TOKEN_RE = re.compile(r"[a-z0-9]+")
_CAMEL_BOUNDARY_RE = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")

_FORBIDDEN_AST_FROM_MODULES: frozenset[str] = frozenset(
    {"math", "cmath", "decimal", "statistics", "numpy", "scipy", "torch", "operator", "importlib", "builtins", "ctypes"}
)
_FORBIDDEN_AST_IMPORT_MODULES: frozenset[str] = _FORBIDDEN_AST_FROM_MODULES | frozenset({"fractions"})
_FORBIDDEN_AST_NAMES: frozenset[str] = frozenset(
    {
        "float", "complex", "pow", "__import__", "eval", "exec", "compile",
        "getattr", "setattr", "globals", "locals", "vars", "builtins", "__builtins__",
    }
)
_FORBIDDEN_AST_ATTRS: frozenset[str] = (_FORBIDDEN_AST_NAMES - frozenset({"compile"})) | frozenset(
    {
        "from_float", "from_decimal", "truediv", "itruediv",
        "__truediv__", "__rtruediv__", "__itruediv__",
        "__floordiv__", "__rfloordiv__", "__float__", "__complex__",
        "__pow__", "__rpow__", "__ipow__",
        "modules", "__dict__", "__subclasses__", "__globals__", "__loader__", "__spec__",
    }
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
    rf"|(?<![a-z0-9])(?:{_ENERGY_PFX}{_ENERGY_SEP})?{_ENERGY_UNIT}\s*(?:[:=]\s*|\s+){_ENERGY_NUM}(?![a-z0-9])"
    rf"|(?<![a-z0-9])tdp[^a-z0-9]*{_ENERGY_NUM}"
    rf"|^[^a-z0-9]*(?:{_ENERGY_PFX}{_ENERGY_SEP})?{_ENERGY_UNIT}[^a-z0-9]*$"
    r"|(?:^|[^a-z0-9])(?:(?:p|n|u|\u03bc|m|k|g|t)?(?:joules?|watts?|j|wh)|kwh|mwh|energy|power)[\s_-]*(?:per|/)[\s_-]*tok(?:en)?s?(?:$|[^a-z0-9])"
    r"|(?:^|[^a-z0-9])tok(?:en)?s?[\s_-]*(?:per|/)[\s_-]*(?:(?:p|n|u|\u03bc|m|k|g|t)?(?:j|joules?|watts?)|wh|kwh|mwh)(?:$|[^a-z0-9])"
    r"|(?:^|[^a-z0-9])per[\s_-]+(?:(?:p|n|u|\u03bc|m|k|g|t)?(?:watts?|joules?)|w|j)(?:$|[^a-z0-9])"
    r"|(?:rapl|nvml|nvidia[\s_-]*smi|(?:^|[^a-z0-9])mah(?:$|[^a-z0-9]))"
    r"|(?:^|[^a-z0-9])(?:less|lower|reduced|fewer)[\s_-]+(?:in[\s_-]+)?(?:energy|power)(?:$|[^a-z0-9])"
    r"|(?:^|[^a-z0-9])(?:energy|power)[\s_-]+(?:use|usage|reduction|savings?|dropped|consumption)(?:$|[^a-z0-9])"
    r"|(?:%|percent)[\s_-]+(?:of[\s_-]+)?(?:(?:stock|baseline|nominal|peak|idle|full|total|gpu|cpu)[\s_-]+)?(?:energy|power)(?:$|[^a-z0-9])"
    ")"
)


class S157VerifyError(ValueError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S157VerifyError(code, message)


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
    raise S157VerifyError("NON_FINITE_JSON", f"non-finite constant: {token!r}")


def load_strict_canonical_json(path: Path) -> Any:
    require_ok(path.is_file(), "MISSING_FILE", path.name)
    raw_bytes = path.read_bytes()
    try:
        text = raw_bytes.decode("ascii")
        parsed = json.loads(text, object_pairs_hook=_no_dup_object_pairs, parse_constant=_reject_non_finite)
    except S157VerifyError:
        raise
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise S157VerifyError("READ_OR_PARSE_ERROR", str(exc)) from exc
    expected_raw = (json.dumps(parsed, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("ascii")
    require_ok(raw_bytes == expected_raw, "RAW_JSON_NOT_CANONICAL", f"non-canonical bytes in {path.name}")
    return parsed


def verify_pure_q_ast(source_text: str) -> None:
    try:
        tree = ast.parse(source_text)
    except SyntaxError as exc:
        raise S157VerifyError("AST_SYNTAX_ERROR", str(exc)) from exc
    for node in ast.walk(tree):
        require_ok(not isinstance(node, ast.Div), "AST_DIV_FORBIDDEN", "ast.Div forbidden")
        require_ok(not isinstance(node, ast.Pow), "AST_POW_FORBIDDEN", "ast.Pow forbidden")
        require_ok(not isinstance(node, ast.Assert), "AST_BARE_ASSERT", "ast.Assert forbidden")
        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            require_ok(tname not in ("float", "complex"), "AST_FLOAT_LITERAL", f"literal {tname}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".", 1)[0]
                require_ok(root_mod not in _FORBIDDEN_AST_IMPORT_MODULES, "AST_FORBIDDEN_IMPORT", alias.name)
        if isinstance(node, ast.ImportFrom):
            require_ok(node.level == 0 and node.module is not None, "AST_RELATIVE_IMPORT", "relative import forbidden")
            mod = node.module.split(".", 1)[0]
            require_ok(mod not in _FORBIDDEN_AST_FROM_MODULES, "AST_FORBIDDEN_IMPORT", node.module)
            for alias in node.names:
                require_ok(alias.name != "*", "AST_WILDCARD_IMPORT", "wildcard import forbidden")
                if node.module == "fractions":
                    require_ok(alias.name == "Fraction" and alias.asname is None, "AST_FRACTION_ALIAS", alias.name)
        if isinstance(node, ast.Name):
            require_ok(node.id not in _FORBIDDEN_AST_NAMES, "AST_FORBIDDEN_NAME", node.id)
        if isinstance(node, ast.Attribute):
            require_ok(node.attr not in _FORBIDDEN_AST_ATTRS, "AST_FORBIDDEN_ATTR", node.attr)
        if isinstance(node, ast.Call):
            if (isinstance(node.func, ast.Name) and node.func.id == "Fraction") or (
                isinstance(node.func, ast.Attribute) and node.func.attr == "Fraction"
            ):
                require_ok(len(node.args) == 2 and not node.keywords, "AST_FRACTION_ARGS", "Fraction requires 2 int args")
                for arg in node.args:
                    require_ok(
                        not isinstance(arg, ast.JoinedStr)
                        and not (isinstance(arg, ast.Constant) and type(arg.value) in (str, bytes)),
                        "AST_FRACTION_STR",
                        "Fraction(str) forbidden",
                    )


def canonical_json_bytes(obj: Any) -> bytes:
    try:
        return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")
    except (TypeError, ValueError) as exc:
        raise S157VerifyError("BAD_JSON", str(exc)) from exc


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
    return "".join(ch for ch in nfkd if unicodedata.category(ch) not in ("Cf", "Mn", "Cc", "Cs", "Co"))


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
                if len(child) == 2 and child[0] == "kernels" and k in _EXPECTED_KERNEL_SYMBOLS:
                    if has_forbidden_energy_claim(v, _path=child):
                        return True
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
# Pure-Z Exact Oracles (H_256, FWHT_256 x bent4, Monarch-2, [16,11,4] SECDED)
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


def monarch16_stage_allones_int(z_in: Sequence[int]) -> List[int]:
    require_ok(len(z_in) == 256, "BAD_MONARCH_LEN", f"len={len(z_in)}")
    z_out = [0] * 256
    for g in range(16):
        col_sum = sum(z_in[c * 16 + g] for c in range(16))
        for r in range(16):
            z_out[g * 16 + r] = col_sum
    return z_out


def a16_encode_u16(data11: int) -> int:
    require_ok(is_strict_int(data11) and 0 <= data11 < 2048, "BAD_DATA11", f"data11={data11!r}")
    dpos = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
    w = 0
    for i, pos in enumerate(dpos):
        if (data11 >> i) & 1:
            w |= 1 << pos
    p1 = (w & 0xAAAA).bit_count() & 1
    p2 = (w & 0xCCCC).bit_count() & 1
    p3 = (w & 0xF0F0).bit_count() & 1
    p4 = (w & 0xFF00).bit_count() & 1
    w |= (p1 << 1) | (p2 << 2) | (p3 << 4) | (p4 << 8)
    p0 = w.bit_count() & 1
    return w | p0


def a16_syndrome_u5(w16: int) -> int:
    require_ok(is_strict_int(w16) and 0 <= w16 <= 0xFFFF, "BAD_W16", f"w16={w16!r}")
    p0 = w16.bit_count() & 1
    p1 = (w16 & 0xAAAA).bit_count() & 1
    p2 = (w16 & 0xCCCC).bit_count() & 1
    p3 = (w16 & 0xF0F0).bit_count() & 1
    p4 = (w16 & 0xFF00).bit_count() & 1
    return p0 | (p1 << 1) | (p2 << 2) | (p3 << 3) | (p4 << 4)


def verify_holosphere_v4_oracles(
    *,
    plain_fn: Any = fwht256_plain_int,
    bent4_fn: Any = fwht256_bent4_int,
    stage_fn: Any = monarch16_stage_allones_int,
    encode_fn: Any = a16_encode_u16,
    syndrome_fn: Any = a16_syndrome_u5,
) -> Dict[str, Any]:
    u = [((i * 19 + 3) % 11) - 5 for i in range(256)]
    h2 = plain_fn(plain_fn(u))
    require_ok(h2 == [256 * x for x in u], "ORACLE_H256_INVOLUTION", "H_256^2 != 256 I")

    y = bent4_fn(u)
    energy_u = sum(x * x for x in u)
    energy_y = sum(v * v for v in y)
    require_ok(energy_y == 256 * energy_u, "ORACLE_PARSEVAL_FAIL", "Parseval mismatch")

    e0 = [1 if i == 0 else 0 for i in range(256)]
    z1 = stage_fn(e0)
    r1 = sum(1 for v in z1 if v != 0)
    z2 = stage_fn(z1)
    r2 = sum(1 for v in z2 if v != 0)
    require_ok(r1 == 16 and r2 == 256, "ORACLE_MONARCH2_REACH", f"reach=({r1},{r2})")

    cw = encode_fn(0x5A3)
    require_ok(syndrome_fn(cw) == 0, "ORACLE_CLEAN_SYND", "clean syndrome != 0")
    sec_healed = 0
    for bit in range(16):
        cor = cw ^ (1 << bit)
        s = syndrome_fn(cor)
        require_ok((s & 1) == 1 and (cor ^ (1 << ((s >> 1) & 15))) == cw, "ORACLE_SEC_HEAL", f"bit={bit}")
        sec_healed += 1
    return {
        "h256_involution_verified": True,
        "bent4_parseval_input_l2_sq": energy_u,
        "bent4_parseval_output_l2_sq": energy_y,
        "monarch1_reach_count": r1,
        "monarch2_full_reach_count": r2,
        "secded_sec_healed": sec_healed,
        "v4_hbm_vocab_bytes": 0,
    }


# ============================================================================
# Self-Bound On-Disk Receipt Verifier (PTXAS + Live Results + Gate Re-Grading)
# ============================================================================

def verify_ptxas_receipt(ptx: Any, *, expected_cu_sha: Optional[str] = None) -> Dict[str, Any]:
    require_ok(type(ptx) is dict, "PTXAS_TYPE", "ptxas must be dict")
    require_ok(ptx.get("schema") == SCHEMA_PTXAS, "PTXAS_SCHEMA", "bad ptxas schema")
    require_ok(
        ptx.get("energy_power_status") == ENERGY_POLICY_STATUS and not has_forbidden_energy_claim(ptx),
        "PTXAS_ENERGY_POLICY",
        "ptxas violates energy policy",
    )
    require_ok(not contains_any_float(ptx), "PTXAS_FLOAT_FORBIDDEN", "ptxas contains float")
    require_ok(frozenset(ptx.keys()) == _PTXAS_KEYS, "PTXAS_KEYS", "bad ptxas keys")
    rsha = ptx["receipt_sha256"]
    require_ok(is_hex64(rsha), "PTXAS_SHA_FORMAT", "bad receipt_sha256")
    require_ok(canonical_sha256(ptx, exclude_key="receipt_sha256") == rsha, "PTXAS_SHA_MISMATCH", "sha mismatch")
    require_ok(ptx["arch"] == "sm_86", "PTXAS_ARCH", "arch != sm_86")
    require_ok(ptx["compile_flags"] == EXPECTED_COMPILE_FLAGS, "PTXAS_FLAGS", "compile_flags mismatch")
    require_ok(type(ptx["nvcc_version"]) is str and len(ptx["nvcc_version"]) > 0, "PTXAS_NVCC", "bad nvcc_version")
    require_ok(ptx["cu_filename"] == KERNEL_CU_FILENAME, "PTXAS_CU_FILE", "bad cu_filename")
    cu_sha = ptx["cu_sha256"]
    require_ok(is_hex64(cu_sha), "PTXAS_CU_SHA", "bad cu_sha256")
    if expected_cu_sha is not None:
        require_ok(cu_sha == expected_cu_sha, "PTXAS_CU_SHA_DISK", "cu_sha256 disk mismatch")

    kernels = ptx["kernels"]
    require_ok(type(kernels) is dict and len(kernels) == 2, "PTXAS_KERNELS", "expected 2 kernels")
    require_ok(frozenset(kernels.keys()) == _EXPECTED_KERNEL_SYMBOLS, "PTXAS_REQUIRED_SYMBOLS", "symbols mismatch")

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
        exp_regs, exp_bar, exp_smem, exp_cas, exp_or, exp_atoms = _EXPECTED_KERNEL_SPECS[name]
        require_ok(
            st["registers"] == exp_regs
            and st["barriers"] == exp_bar
            and st["smem_bytes"] == exp_smem
            and st["atom_cas_sys_insns"] == exp_cas
            and st["red_or_sys_insns"] == exp_or
            and st["atoms_smem_insns"] == exp_atoms,
            "PTXAS_KERNEL_SPEC",
            name,
        )
    require_ok(
        ptx["total_kernels"] == 2
        and ptx["zero_spill_kernels"] == 2
        and ptx["nonzero_spill_kernels"] == 0
        and nonzero == 0,
        "PTXAS_SPILL_FAIL",
        f"nonzero={nonzero}",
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
    require_ok(res.get("schema") == SCHEMA_RESULTS, "RESULTS_SCHEMA", "bad schema")
    require_ok(res.get("protocol_id") == "PREREG-S157", "RESULTS_PROTOCOL", "bad protocol_id")
    require_ok(
        res.get("energy_power_status") == ENERGY_POLICY_STATUS and not has_forbidden_energy_claim(res),
        "RESULTS_ENERGY_POLICY",
        "results violates energy policy",
    )
    require_ok(not contains_any_float(res), "RESULTS_FLOAT_FORBIDDEN", "results contains float")
    require_ok(frozenset(res.keys()) == _RESULTS_KEYS, "RESULTS_KEYS", "bad results keys")

    rsha = res["result_sha256"]
    require_ok(is_hex64(rsha), "RESULTS_SHA_FORMAT", "bad result_sha256")
    require_ok(canonical_sha256(res, exclude_key="result_sha256") == rsha, "RESULTS_SHA_MISMATCH", "sha mismatch")

    require_ok(is_hex64(res["prereg_sha256"]), "RESULTS_PREREG_SHA", "bad prereg_sha256")
    if expected_prereg_sha is not None:
        require_ok(res["prereg_sha256"] == expected_prereg_sha, "RESULTS_PREREG_DISK", "prereg disk mismatch")

    hw = res["hardware"]
    require_ok(
        type(hw) is dict
        and frozenset(hw.keys()) == _HARDWARE_KEYS
        and type(hw["device"]) is str
        and len(hw["device"]) > 0
        and hw["sm"] == "8.6"
        and hw["nvcc_version"] == ptx["nvcc_version"],
        "RESULTS_HARDWARE",
        "invalid hardware block",
    )

    sb = res["source_bindings"]
    require_ok(type(sb) is dict and frozenset(sb.keys()) == _SOURCE_BINDINGS_KEYS, "RESULTS_BINDINGS", "bad source_bindings")
    require_ok(
        sb["kernel_cu_filename"] == KERNEL_CU_FILENAME
        and sb["bench_cu_filename"] == BENCH_CU_FILENAME
        and sb["ptxas_receipt_filename"] == PTXAS_FILENAME,
        "RESULTS_BINDING_FILES",
        "bad binding filenames",
    )
    require_ok(sb["kernel_cu_sha256"] == ptx["cu_sha256"], "RESULTS_CU_BIND", "kernel cu sha mismatch")
    require_ok(sb["ptxas_receipt_sha256"] == ptx["receipt_sha256"], "RESULTS_PTX_BIND", "ptxas sha mismatch")
    require_ok(is_hex64(sb["bench_cu_sha256"]), "RESULTS_BENCH_SHA", "bad bench_cu_sha256")
    if expected_bench_cu_sha is not None:
        require_ok(sb["bench_cu_sha256"] == expected_bench_cu_sha, "RESULTS_BENCH_DISK", "bench disk mismatch")

    sil = res["silicon_e2e_bench"]
    require_ok(type(sil) is dict and frozenset(sil.keys()) == _SILICON_KEYS, "RESULTS_SILICON", "bad silicon_e2e_bench")
    for k in ("clean_packed_u32", "clean_sys_atomics", "v4_sec16_packed_u32", "v4_sec16_sys_atomics"):
        require_ok(is_strict_int(sil[k]) and sil[k] >= 0, "RESULTS_SIL_INT", k)
    e_v3_1 = parse_q(sil["v3_1l_fp64_max_err_q"], code="RESULTS_SIL_Q")
    e_v4_1 = parse_q(sil["v4_1l_fp64_max_err_q"], code="RESULTS_SIL_Q")
    e_v4_4 = parse_q(sil["v4_4l_fp64_max_err_q"], code="RESULTS_SIL_Q")
    e_sec_h = parse_q(sil["v4_sec16_hidden_max_abs_err_q"], code="RESULTS_SIL_Q")
    e_sec_l = parse_q(sil["v4_sec16_logits_max_abs_err_q"], code="RESULTS_SIL_Q")
    us_v3_1 = parse_q(sil["v3_scalar_1l_us_per_tok_q"], code="RESULTS_SIL_Q")
    us_v4_1 = parse_q(sil["v4_monarch2_1l_us_per_tok_q"], code="RESULTS_SIL_Q")
    tps_v4_1 = parse_q(sil["v4_monarch2_1l_tok_per_s_q"], code="RESULTS_SIL_Q")
    us_v3_4 = parse_q(sil["v3_scalar_4l_us_per_tok_q"], code="RESULTS_SIL_Q")
    us_v4_4 = parse_q(sil["v4_monarch2_4l_us_per_tok_q"], code="RESULTS_SIL_Q")
    tps_v4_4 = parse_q(sil["v4_monarch2_4l_tok_per_s_q"], code="RESULTS_SIL_Q")
    for ev in (e_v3_1, e_v4_1, e_v4_4):
        require_ok(Fraction(0, 1) <= ev < Fraction(1, 100000), "RESULTS_PARITY_BOUND", f"err={ev}")
    for uv in (us_v3_1, us_v4_1, us_v3_4, us_v4_4):
        require_ok(uv > Fraction(0, 1), "RESULTS_US_POS", f"us={uv}")
    require_ok(tps_v4_1 == q_div(Fraction(1000000, 1), us_v4_1), "RESULTS_TPS_1L", "1L tok/s mismatch")
    require_ok(tps_v4_4 == q_div(Fraction(1000000, 1), us_v4_4), "RESULTS_TPS_4L", "4L tok/s mismatch")

    study = res["e2e_bpb_study"]
    require_ok(type(study) is dict and frozenset(study.keys()) == _STUDY_KEYS, "RESULTS_STUDY", "bad e2e_bpb_study")
    expected_seeds = study["seeds"]
    require_ok(
        is_hex64(study["corpus_manifest_sha256"])
        and is_hex64(study["train_bin_sha256"])
        and is_hex64(study["eval_bin_sha256"])
        and expected_seeds == [42, 137, 2026]
        and all(is_strict_int(s) for s in expected_seeds)
        and study["d_model"] == 512
        and study["rope_base"] == 500000
        and study["eval_contexts"] == _EXPECTED_CTX_META
        and study["tokens_per_seed"] == study["batch_size"] * study["train_seq_len"] * study["steps_per_seed"],
        "RESULTS_STUDY_META",
        "invalid study metadata",
    )
    h256_err = parse_q(study["h256_ortho_fp64_max_err_q"], code="RESULTS_H256_ERR")
    require_ok(Fraction(0, 1) <= h256_err <= Fraction(1, 100000000000), "RESULTS_H256_BOUND", f"err={h256_err}")

    arms = study["arms"]
    require_ok(type(arms) is dict and frozenset(arms.keys()) == frozenset(_EXPECTED_ARMS), "RESULTS_ARMS", "bad arms")
    arm_means: Dict[str, Dict[str, Fraction]] = {}
    arm_seeds: Dict[str, Dict[str, List[Fraction]]] = {}
    for arm_name in _EXPECTED_ARMS:
        entry = arms[arm_name]
        require_ok(type(entry) is dict and frozenset(entry.keys()) == _ARM_KEYS, "RESULTS_ARM_TYPE", arm_name)
        exp_p, exp_b, exp_in, exp_out = _EXPECTED_HEAD_SPECS[arm_name]
        require_ok(
            entry["head_params"] == exp_p
            and entry["head_fp16_bytes"] == exp_b
            and entry["hbm_input_vocab_bytes"] == exp_in
            and entry["hbm_output_vocab_bytes"] == exp_out
            and is_strict_int(entry["total_params"])
            and entry["total_params"] > 0,
            "RESULTS_ARM_BYTES",
            arm_name,
        )
        seeds_list = entry["seeds"]
        require_ok(type(seeds_list) is list and len(seeds_list) == 3, "RESULTS_ARM_SEEDS", arm_name)
        row_seeds: List[int] = []
        per_ctx_vals: Dict[str, List[Fraction]] = {ck: [] for ck in _EXPECTED_CONTEXTS}
        for row in seeds_list:
            require_ok(
                type(row) is dict and frozenset(row.keys()) == _SEED_KEYS and is_strict_int(row["seed"]),
                "RESULTS_SEED_ROW",
                arm_name,
            )
            row_seeds.append(row["seed"])
            wall_s = parse_q(row["train_wall_s_q"], code="RESULTS_SEED_WALL")
            require_ok(wall_s > Fraction(0, 1), "RESULTS_SEED_WALL_POS", arm_name)
            ctxs = row["contexts"]
            require_ok(type(ctxs) is dict and frozenset(ctxs.keys()) == frozenset(_EXPECTED_CONTEXTS), "RESULTS_SEED_CTXS", arm_name)
            for ck in _EXPECTED_CONTEXTS:
                c_row = ctxs[ck]
                require_ok(
                    type(c_row) is dict
                    and frozenset(c_row.keys()) == _CTX_EVAL_KEYS
                    and is_strict_int(c_row["eval_tokens"])
                    and c_row["eval_tokens"] == 65536,
                    "RESULTS_CTX_ROW",
                    f"{arm_name}.{ck}",
                )
                v_fp16 = parse_q(c_row["eval_bpb_q"], code="RESULTS_CTX_BPB")
                v_bf16 = parse_q(c_row["eval_bpb_bf16_q"], code="RESULTS_CTX_BPB")
                qdiff = parse_q(c_row["fp16_quant_bpb_diff_q"], code="RESULTS_CTX_BPB")
                require_ok(v_fp16 > Fraction(0, 1) and v_bf16 > Fraction(0, 1), "RESULTS_CTX_BPB_POS", f"{arm_name}.{ck}")
                require_ok(qdiff == abs(v_fp16 - v_bf16), "RESULTS_CTX_QDIFF", f"{arm_name}.{ck}")
                per_ctx_vals[ck].append(v_fp16)
        require_ok(row_seeds == expected_seeds, "RESULTS_SEED_ORDER", arm_name)
        stored_means = entry["mean_eval_bpb_by_ctx_q"]
        require_ok(type(stored_means) is dict and frozenset(stored_means.keys()) == frozenset(_EXPECTED_CONTEXTS), "RESULTS_MEANS_KEYS", arm_name)
        arm_means[arm_name] = {}
        for ck in _EXPECTED_CONTEXTS:
            calc_m = q_div_int(sum(per_ctx_vals[ck], Fraction(0, 1)), 3)
            require_ok(parse_q(stored_means[ck], code="RESULTS_MEAN_Q") == calc_m, "RESULTS_MEAN_MISMATCH", f"{arm_name}.{ck}")
            arm_means[arm_name][ck] = calc_m
        arm_seeds[arm_name] = per_ctx_vals

    cs = res["context_summary"]
    require_ok(type(cs) is dict and frozenset(cs.keys()) == frozenset(_EXPECTED_CONTEXTS), "RESULTS_CS", "bad context_summary")
    g1_calc = True
    for ck in _EXPECTED_CONTEXTS:
        crow = cs[ck]
        require_ok(type(crow) is dict and frozenset(crow.keys()) == _CTX_SUMMARY_KEYS, "RESULTS_CS_ROW", ck)
        m_sc = arm_means["V3_ScalarFWHT"][ck]
        m_v4 = arm_means["V4_Monarch2BiasFWHT"][ck]
        m_lr = arm_means["V3_LowRank16Bias"][ck]
        m_dn = arm_means["V3_DenseHead"][ck]
        lift_sc = m_sc - m_v4
        lift_lr = m_lr - m_v4
        gap_dn = m_v4 - m_dn
        dense_span = m_sc - m_dn
        gap_closed = q_div(lift_sc, dense_span) if dense_span > Fraction(0, 1) else Fraction(0, 1)
        lt_sc = all(a < b for a, b in zip(arm_seeds["V4_Monarch2BiasFWHT"][ck], arm_seeds["V3_ScalarFWHT"][ck]))
        lt_lr = all(a < b for a, b in zip(arm_seeds["V4_Monarch2BiasFWHT"][ck], arm_seeds["V3_LowRank16Bias"][ck]))

        require_ok(parse_q(crow["v4_lift_over_scalar_q"]) == lift_sc, "RESULTS_CS_LIFT_SC", ck)
        require_ok(parse_q(crow["v4_lift_over_lowrank16_q"]) == lift_lr, "RESULTS_CS_LIFT_LR", ck)
        require_ok(parse_q(crow["v4_minus_dense_q"]) == gap_dn, "RESULTS_CS_GAP_DN", ck)
        require_ok(parse_q(crow["dense_gap_scalar_minus_dense_q"]) == dense_span, "RESULTS_CS_SPAN", ck)
        require_ok(parse_q(crow["v4_gap_closed_fraction_q"]) == gap_closed, "RESULTS_CS_GCLOSED", ck)
        require_ok(crow["v4_lt_scalar_all_seeds"] is lt_sc and crow["v4_lt_lowrank16_all_seeds"] is lt_lr, "RESULTS_CS_FLAGS", ck)

        if not (lift_sc >= Fraction(1, 2) and lt_lr):
            g1_calc = False
        if ck in ("T2048", "T8192") and not (gap_dn <= Fraction(1, 5)):
            g1_calc = False

    g2_calc = (
        ptx["nonzero_spill_kernels"] == 0
        and ptx["total_kernels"] == 2
        and sil["clean_packed_u32"] == 0
        and sil["clean_sys_atomics"] == 0
        and sil["v4_sec16_packed_u32"] == 16
        and sil["v4_sec16_sys_atomics"] == 1
        and e_sec_h == Fraction(0, 1)
        and e_sec_l == Fraction(0, 1)
        and us_v4_1 <= Fraction(25, 1)
    )
    gates = res["gates"]
    require_ok(
        type(gates) is dict
        and frozenset(gates.keys()) == _GATES_KEYS
        and gates["G1_e2e_multicontext_quality"] is g1_calc
        and gates["G2_fused_sm86_zero_spill_and_latency"] is g2_calc,
        "RESULTS_GATES_MISMATCH",
        "recomputed gates mismatch",
    )
    if g1_calc and g2_calc:
        expected_verdict = "CONFIRMED"
    elif g1_calc or g2_calc:
        expected_verdict = "PARTIAL"
    else:
        expected_verdict = "FALSIFIED"
    require_ok(res["verdict"] == expected_verdict, "RESULTS_VERDICT_MISMATCH", f"expected={expected_verdict}")
    return res


def verify_on_disk(track_dir: Path) -> Dict[str, Any]:
    verify_pure_q_ast(Path(__file__).resolve().read_text(encoding="utf-8"))
    prereg_path = track_dir.joinpath(PREREG_FILENAME)
    kernel_path = track_dir.joinpath(KERNEL_CU_FILENAME)
    bench_path = track_dir.joinpath(BENCH_CU_FILENAME)
    ptx_path = track_dir.joinpath(PTXAS_FILENAME)
    res_path = track_dir.joinpath(RESULTS_FILENAME)

    prereg_sha = sha256_file(prereg_path)
    kernel_sha = sha256_file(kernel_path)
    bench_sha = sha256_file(bench_path)
    ptx = load_strict_canonical_json(ptx_path)
    res = load_strict_canonical_json(res_path)

    verify_ptxas_receipt(ptx, expected_cu_sha=kernel_sha)
    verify_results_receipt(res, ptx, expected_prereg_sha=prereg_sha, expected_bench_cu_sha=bench_sha)
    oracles = verify_holosphere_v4_oracles()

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
        "holosphere_v4_oracles": oracles,
    }
    summary["summary_sha256"] = canonical_sha256(summary)
    return summary


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Pure-Q / Pure-Z Verifier for Track S157 HoloSphere-V4 E2E")
    parser.add_argument("--check", action="store_true", help="Verify on-disk receipts and oracles")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON summary")
    parser.add_argument("--track-dir", type=str, default=None, help="Override track directory")
    parser.add_argument("--require-verdict", type=str, default=None, help="Fail closed unless verdict matches")
    args = parser.parse_args(argv)

    tdir = Path(args.track_dir) if args.track_dir is not None else Path(__file__).resolve().parent
    try:
        summary = verify_on_disk(tdir)
        if args.require_verdict is not None:
            require_ok(
                summary["verdict"] == args.require_verdict,
                "VERDICT_REQUIREMENT_FAILED",
                f"expected={args.require_verdict} got={summary['verdict']}",
            )
    except S157VerifyError as exc:
        sys.stderr.write(json.dumps({"status": "ERROR", "code": exc.code, "message": exc.message}, sort_keys=True) + "\n")
        return 2

    if args.json:
        sys.stdout.write(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    else:
        sys.stdout.write(f"PASS {summary['verdict']} result_sha256={summary['result_sha256']}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
