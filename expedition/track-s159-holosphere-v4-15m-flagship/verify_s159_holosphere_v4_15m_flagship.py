#!/usr/bin/env python3
"""Pure-Q / Pure-Z Fail-Closed Verifier for Track S159 (EXP-Q41): Flagship 15M Zero-HBM-Vocab HoloSphere-V4.

Zero-float, zero-ast.Div, pure-stdlib, self-bound on-disk verifier enforcing:
  1. Strict canonical-JSON, duplicate-key refusal, non-finite/overflow refusal, \\Z regex anchors,
     closed nested key allowlists, and on-disk SHA-256 bindings for PREREG_S159.md, head CUDA
     source, ptxas receipt, and flagship results JSON.
  2. Built-in pure-Q AST self-audit blocking ast.Div, ast.Pow, ast.Assert, float/complex
     literals, forbidden imports/relative/wildcard imports, dunder float escapes, and str Fraction.
  3. Exact sm_86 ptxas & cuobjdump SASS zero-spill verification (27 regs, 1 barrier, 20,480 B SMEM,
     0 B stack/spills, 0 LDL/STL).
  4. Pure-Z algebraic oracles: H_256 involution, FWHT_256 x bent4 Parseval, 1-stage (16/256) vs
     2-stage (256/256) Monarch reachability, and [16,11,4] SECDED 16/16 SEC heal + DED detect.
  5. Exact pure-Q recomputation of Row0/Row3 comparisons across T=512/2048/8192, FP16 quant diff,
     decode tok/s = 1e6 / us, G1_flagship_quality, G2_a16_secded_export_and_rollback, verdict
     (--require-verdict), and 93/93 bad / 53/53 good uncontrolled-laptop energy guard.

SPDX-License-Identifier: Apache-2.0
"""

from __future__ import annotations

import argparse
import ast
from collections.abc import Mapping, Sequence as AbcSequence, Set as AbcSet
import errno
from fractions import Fraction
import hashlib
import json
import numbers
import os
from pathlib import Path
import re
import stat
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple
import unicodedata

SCHEMA_PTXAS = "holosphere.track_s159.ptxas_zero_spill_receipt.v1"
SCHEMA_RESULTS = "holosphere.track_s159.holosphere_v4_15m_flagship_results.v1"
SCHEMA_VERIFY = "holosphere.track_s159.verification_summary.v1"
ENERGY_POLICY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
EXPECTED_COMPILE_FLAGS = (
    "-O3 -std=c++17 -arch=sm_86 --ptxas-options=-v --Werror all-warnings "
    "--shared -Xcompiler -fPIC,-Wall,-Wextra,-Werror"
)

PREREG_FILENAME = "PREREG_S159.md"
HEAD_CU_FILENAME = "s159_monarch2_head_launcher_sm86.cu"
PTXAS_FILENAME = "ptxas_s159_zero_spill_receipt.json"
RESULTS_FILENAME = "s159_holosphere_v4_15m_flagship_results.json"

V4_HEAD_SYMBOL = (
    "_ZN23holosphere_v4_head_sm8642holosphere_v4_monarch2_bias_fwht_head_sm86E"
    "PKfPK5uint4S4_PK6__halfPf"
)
_EXPECTED_KERNEL_SPECS: Dict[str, Tuple[int, int, int]] = {
    V4_HEAD_SYMBOL: (27, 1, 20480),
}
_EXPECTED_KERNEL_SYMBOLS: frozenset[str] = frozenset(_EXPECTED_KERNEL_SPECS.keys())

REF_ROW0_T512_Q = "3736193/1000000"
REF_ROW0_T2048_Q = "1827143/500000"
REF_ROW0_T8192_Q = "1796667/500000"
REF_ROW3_T512_Q = "1450551/500000"
REF_ROW3_T2048_Q = "735561/250000"
REF_ROW3_T8192_Q = "1291579/500000"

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
        "registers", "barriers", "smem_bytes", "ldl_insns", "stl_insns",
    }
)
_RESULTS_KEYS: frozenset[str] = frozenset(
    {
        "schema", "protocol_id", "prereg_sha256", "energy_power_status",
        "hardware", "source_bindings", "corpus", "reference_baselines",
        "holosphere_v4_flagship", "comparisons", "sop13_export_and_secded",
        "live_sm86_e2e_verification", "gates", "verdict", "result_sha256",
    }
)
_HARDWARE_KEYS: frozenset[str] = frozenset({"device", "sm", "nvcc_version"})
_SOURCE_BINDINGS_KEYS: frozenset[str] = frozenset(
    {"head_cu_filename", "head_cu_sha256", "ptxas_receipt_filename", "ptxas_receipt_sha256"}
)
_CORPUS_KEYS: frozenset[str] = frozenset(
    {"manifest_sha256", "train_sha256", "train_bytes", "eval_sha256", "eval_bytes", "strict_sha256_doc_overlap_count"}
)
_REF_BASELINES_KEYS: frozenset[str] = frozenset({"Row0_RoPE_nGPT", "Row3_HoloSphereV3"})
_ROW0_KEYS: frozenset[str] = frozenset(
    {"eval_bpb_t512_q", "eval_bpb_t2048_tail512_q", "eval_bpb_t8192_tail1024_q", "input_embedding_params", "total_params"}
)
_ROW3_KEYS: frozenset[str] = frozenset(
    {
        "eval_bpb_t512_q", "eval_bpb_t2048_tail512_q", "eval_bpb_t8192_tail1024_q",
        "input_embedding_params", "output_head_params", "total_params",
    }
)
_V4_FLAGSHIP_KEYS: frozenset[str] = frozenset(
    {
        "d_model", "d_ff", "n_heads", "n_layers", "vocab_out", "input_vocab_size",
        "input_embedding_params", "causal_byte_conv_params", "head_params", "head_fp16_bytes",
        "hbm_input_vocab_bytes", "hbm_output_vocab_bytes", "total_params",
        "steps", "batch_size", "seq_len", "total_train_tokens", "seed", "peak_lr_q",
        "h256_ortho_fp64_max_err_q", "head_sm86_pretrain_parity_max_err_q",
        "train_wall_pure_s_q", "train_wall_total_s_q", "train_tok_per_s_q",
        "prefill_b1_t8192_tok_per_s_q", "peak_vram_allocated_mib_q", "under_6_5_gib",
        "ef_last_step_a16_tensors", "ef_last_step_max_ef_over_s_q",
        "best_eval", "eval_history", "train_curve",
    }
)
_EVAL_ROW_KEYS: frozenset[str] = frozenset(
    {
        "step", "tokens_seen", "eval_bpb_t512_q", "eval_bpb_t2048_tail512_q",
        "eval_bpb_t8192_tail1024_q", "eval_bpb_t8192_bf16_q", "fp16_quant_bpb_diff_t8192_q",
    }
)
_TRAIN_ROW_KEYS: frozenset[str] = frozenset({"step", "lr_q", "train_bpb_q"})
_COMPARISON_KEYS: frozenset[str] = frozenset(
    {
        "row0_minus_v4_t512_q", "row0_minus_v4_t2048_q", "row0_minus_v4_t8192_q",
        "v4_minus_row3_t512_q", "v4_minus_row3_t2048_q", "v4_minus_row3_t8192_q",
    }
)
_EXPORT_KEYS: frozenset[str] = frozenset(
    {
        "staging_dir_name", "saved_outside_expedition", "hf_uploaded",
        "model_safetensors_bytes", "model_safetensors_sha256",
        "hf_config_sha256", "hf_verification_receipt_sha256", "hf_leak_hits",
        "packed_a16_layers", "total_a16_blocks", "packed_a16_bytes",
        "export_syndrome_errors", "reload_syndrome_errors",
        "max_ste_dequant_abs_err_q", "export_max_logit_abs_err_q", "export_greedy_match_64_of_64",
    }
)
_SM86_KEYS: frozenset[str] = frozenset(
    {
        "sm86_max_logit_abs_err_q", "sm86_greedy_match_64_of_64",
        "clean_canary_sec", "clean_canary_ded",
        "sec16_injected_faults", "sec16_logit_max_abs_err_q", "sec16_tokens_bit_exact_32_of_32",
        "sec16_live_sys_canary_sec", "sec16_live_sys_canary_ded", "razor_tier1_action",
        "ded_detected_step", "ded_live_sys_canary_ded", "weft_pi16_bytes", "weft_pi16_sha256",
        "razor_tier2_action", "razor_ded_latch_epochs", "rollback_state_max_abs_diff_q",
        "recovered_tokens_bit_exact_64_of_64",
        "raw_decode_us_per_tok_q", "raw_decode_tok_per_s_q",
        "cuda_graph_decode_us_per_tok_q", "cuda_graph_decode_tok_per_s_q",
        "sample_prompt", "sample_generated_ids_16", "sample_generated_hex",
    }
)
_GATES_KEYS: frozenset[str] = frozenset({"G1_flagship_quality", "G2_a16_secded_export_and_rollback"})

_HEX64_RE = re.compile(r"\A[0-9a-f]{64}\Z")
_HEX_EVEN_RE = re.compile(r"\A(?:[0-9a-f]{2})*\Z")
_Q_STR_RE = re.compile(r"\A-?[0-9]+/[1-9][0-9]*\Z")
_ALNUM_TOKEN_RE = re.compile(r"[a-z0-9]+")
_CAMEL_BOUNDARY_RE = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")

_FORBIDDEN_AST_FROM_MODULES: frozenset[str] = frozenset(
    {
        "math", "cmath", "decimal", "statistics", "numpy", "scipy", "torch",
        "operator", "_operator", "importlib", "builtins", "ctypes", "time", "random",
    }
)
_FORBIDDEN_AST_IMPORT_MODULES: frozenset[str] = _FORBIDDEN_AST_FROM_MODULES | frozenset({"fractions"})
_FORBIDDEN_AST_NAMES: frozenset[str] = frozenset(
    {
        "float", "complex", "pow", "format", "divmod", "round", "type",
        "__import__", "eval", "exec", "compile",
        "getattr", "setattr", "globals", "locals", "vars", "builtins", "__builtins__",
    }
)
_FORBIDDEN_AST_ATTRS: frozenset[str] = (_FORBIDDEN_AST_NAMES - frozenset({"compile"})) | frozenset(
    {
        "from_float", "from_decimal", "truediv", "itruediv",
        "__truediv__", "__rtruediv__", "__itruediv__",
        "__floordiv__", "__rfloordiv__", "__float__", "__complex__",
        "__pow__", "__rpow__", "__ipow__",
        "__getattribute__", "__getattr__", "__class__", "__mro__", "__bases__", "__base__", "__new__",
        "real", "imag", "conjugate", "fromhex", "hex", "as_integer_ratio", "is_integer",
        "modules", "__dict__", "__subclasses__", "__globals__", "__loader__", "__spec__",
    }
)

_FORBIDDEN_ENERGY_KEYS: frozenset[str] = frozenset(
    {
        "w", "pw", "nw", "uw", "mw", "kw", "gw", "tw",
        "wh", "whr", "whrs", "mwh", "kwh",
        "pj", "nj", "uj", "mj", "kj", "gj", "tj",
        "tdp", "pwr", "watt", "watts", "wattage", "joule", "joules",
        "millijoule", "millijoules", "energy", "power", "edp",
        "rapl", "nvml", "nvidiasmi", "mah",
    }
)
_FORBIDDEN_COMPACT_KEY_RE = re.compile(
    r"(?:(?:tera|giga|mega|kilo|milli|micro|nano|pico)?(?:watt(?:age|s|hours?)?|joules?)"
    r"|power(?:draw|cap|limit|use|usage|consumption|metric|status)"
    r"|(?:gpu|cpu|avg|max|min|peak|idle|total|pkg|dram|board)power"
    r"|energy(?:use|usage|per|metric|consumption)"
    r"|mjpertok|mjtok|jpertok|ujpertok|kwh|mwh|whpertok|tdp|rapl|nvml|nvidiasmi)"
)
_ENERGY_PFX = r"(?:p|n|u|\u03bc|m|k|g|t|pico|nano|micro|milli|kilo|mega|giga|tera)"
_ENERGY_UNIT = r"(?:watt[^a-z0-9]*hours?|watthours?|wattage|watts?|joules?|whrs?|wh|w|j|tdp)"
_ENERGY_UNIT_LABELED = r"(?:watt[^a-z0-9]*hours?|watthours?|wattage|watts?|joules?|whrs?|wh|w|tdp)"
_ENERGY_SEP = r"[^a-z0-9]*"
_ENERGY_NUM = r"\d+(?:[.,]\d+)*(?:e[+-]?\d+)?"
_ENERGY_WORD_NUM = (
    r"(?:zero|one|two|three|four|five|six|seven|eight|nine|ten|eleven|twelve|thirteen|fourteen|"
    r"fifteen|sixteen|seventeen|eighteen|nineteen|twenty|thirty|forty|fifty|sixty|seventy|eighty|"
    r"ninety|hundred|thousand)"
)
_FORBIDDEN_ENERGY_VALUE_RE = re.compile(
    "(?:"
    rf"{_ENERGY_NUM}{_ENERGY_SEP}(?:{_ENERGY_PFX}{_ENERGY_SEP})?{_ENERGY_UNIT}(?![a-z0-9])(?!/\s|/[oO](?![a-z0-9]))"
    rf"|(?<![a-z0-9])(?:(?:{_ENERGY_PFX}{_ENERGY_SEP})?{_ENERGY_UNIT_LABELED}|{_ENERGY_PFX}{_ENERGY_SEP}j)(?:\s*[:=]\s*|\s+){_ENERGY_NUM}(?![a-z0-9])"
    rf"|(?<![a-z0-9])j\s*:\s*{_ENERGY_NUM}(?![a-z0-9])"
    rf"|(?<![a-z0-9])(?:energy|power)(?:\s*[:=]\s*|\s+){_ENERGY_NUM}(?![a-z0-9])"
    rf"|(?<![a-z0-9]){_ENERGY_WORD_NUM}(?:[\s-]+{_ENERGY_WORD_NUM}){{0,4}}[\s-]+(?:(?:pico|nano|micro|milli|kilo|mega|giga|tera)[\s-]*)?(?:watts?|joules?|watt[\s-]*hours?)(?![a-z0-9])"
    rf"|(?<![a-z0-9]){_ENERGY_NUM}\s*(?:m|u|\u03bc)?a(?:mps?|mperes?)?(?![a-z0-9]).{{0,24}}{_ENERGY_NUM}\s*(?:m|k)?v(?:olts?)?(?![a-z0-9])"
    rf"|(?<![a-z0-9]){_ENERGY_NUM}\s*(?:m|k)?v(?:olts?)?(?![a-z0-9]).{{0,24}}{_ENERGY_NUM}\s*(?:m|u|\u03bc)?a(?:mps?|mperes?)?(?![a-z0-9])"
    rf"|(?<![a-z0-9])tdp[^a-z0-9]*{_ENERGY_NUM}"
    rf"|^[^a-z0-9]*(?:(?:{_ENERGY_PFX}{_ENERGY_SEP})?{_ENERGY_UNIT_LABELED}|{_ENERGY_PFX}{_ENERGY_SEP}j)[^a-z0-9]*$"
    r"|(?:^|[^a-z0-9])(?:(?:p|n|u|\u03bc|m|k|g|t)?(?:joules?|watts?|j|wh)|kwh|mwh|energy|power)[\s_-]*(?:per|/)[\s_-]*tok(?:en)?s?(?:$|[^a-z0-9])"
    r"|(?:^|[^a-z0-9])(?:p|n|u|\u03bc|m|k|g|t)?w[\s_-]*(?:per|/)[\s_-]*tok(?:en)?s?(?:$|[^a-z0-9])"
    r"|(?:^|[^a-z0-9])tok(?:en)?s?[\s_-]*(?:per|/)[\s_-]*(?:(?:p|n|u|\u03bc|m|k|g|t)?(?:j|joules?|watts?|wh)|kwh|mwh)(?:$|[^a-z0-9])"
    r"|(?:^|[^a-z0-9])per[\s_-]+(?:(?:p|n|u|\u03bc|m|k|g|t)?(?:watts?|joules?)|w|j)(?:$|[^a-z0-9])"
    r"|(?:rapl|nvml|nvidia[\s_-]*smi|(?:^|[^a-z0-9])mah(?:$|[^a-z0-9]))"
    r"|(?:^|[^a-z0-9])(?:less|lower|reduced|fewer)[\s_-]+(?:in[\s_-]+)?(?:energy|power)(?:$|[^a-z0-9])"
    r"|(?:^|[^a-z0-9])(?:energy|power)[\s_-]+(?:use|usage|reduction|savings?|dropped|consumption)(?:$|[^a-z0-9])"
    r"|(?:%|percent)[\s_-]+(?:of[\s_-]+)?(?:(?:stock|baseline|nominal|peak|idle|full|total|gpu|cpu)[\s_-]+)?(?:energy|power)(?:$|[^a-z0-9])"
    ")"
)


class S159VerifyError(ValueError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S159VerifyError(code, message)


def is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def is_hex64(val: Any) -> bool:
    return isinstance(val, str) and bool(_HEX64_RE.match(val))


def _no_dup_object_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        require_ok(k not in out, "DUPLICATE_JSON_KEY", f"duplicate key: {k!r}")
        out[k] = v
    return out


def _reject_non_finite(token: str) -> Any:
    raise S159VerifyError("NON_FINITE_JSON", f"non-finite constant: {token!r}")


_MAX_JSON_INT_DIGITS = 1024
_MAX_READ_BYTES = 4 * 1024 * 1024
_MAX_JSON_DEPTH = 64


def _parse_strict_json_int(raw: str) -> int:
    digits = raw[1:] if raw.startswith("-") else raw
    require_ok(len(digits) <= _MAX_JSON_INT_DIGITS, "INT_DIGIT_LIMIT", f"int exceeds {_MAX_JSON_INT_DIGITS} digits")
    return int(raw)


def _reject_json_float(raw: str) -> Any:
    raise S159VerifyError("FLOAT_JSON_FORBIDDEN", f"float literal forbidden in JSON: {raw!r}")


def _check_no_symlink_ancestors(path: Path) -> None:
    for anc in path.absolute().parents:
        require_ok(not anc.is_symlink(), "SYMLINK_FORBIDDEN", anc.name)


def _read_stream_bounded(fh: Any, max_bytes: int, name: str) -> bytes:
    chunks: List[bytes] = []
    total = 0
    while True:
        blk = fh.read(65536)
        if not blk:
            break
        total += len(blk)
        require_ok(total <= max_bytes, "STREAM_TOO_LARGE", name)
        chunks.append(blk)
    return b"".join(chunks)


def _read_regular_bytes_nofollow(path: Path, *, max_bytes: int = _MAX_READ_BYTES) -> bytes:
    _check_no_symlink_ancestors(path)
    try:
        fd = os.open(str(path), os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as exc:
        code = "SYMLINK_FORBIDDEN" if exc.errno == errno.ELOOP else "MISSING_FILE"
        raise S159VerifyError(code, path.name) from exc
    fst = os.fstat(fd)
    if not stat.S_ISREG(fst.st_mode):
        os.close(fd)
        raise S159VerifyError("NOT_REGULAR_FILE", path.name)
    if fst.st_size > max_bytes:
        os.close(fd)
        raise S159VerifyError("FILE_TOO_LARGE", path.name)
    with os.fdopen(fd, "rb") as fh:
        return _read_stream_bounded(fh, max_bytes, path.name)


def _check_json_depth(obj: Any, depth: int = 0) -> None:
    require_ok(depth <= _MAX_JSON_DEPTH, "JSON_DEPTH_LIMIT", f"depth > {_MAX_JSON_DEPTH}")
    if isinstance(obj, dict):
        for v in obj.values():
            _check_json_depth(v, depth + 1)
    elif isinstance(obj, list):
        for item in obj:
            _check_json_depth(item, depth + 1)


def load_strict_canonical_json_with_sha256(path: Path) -> Tuple[Any, str]:
    raw_bytes = _read_regular_bytes_nofollow(path)
    try:
        text = raw_bytes.decode("ascii")
        parsed = json.loads(
            text,
            object_pairs_hook=_no_dup_object_pairs,
            parse_constant=_reject_non_finite,
            parse_int=_parse_strict_json_int,
            parse_float=_reject_json_float,
        )
        _check_json_depth(parsed)
        expected_raw = (json.dumps(parsed, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("ascii")
    except S159VerifyError:
        raise
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError, OverflowError, RecursionError) as exc:
        raise S159VerifyError("READ_OR_PARSE_ERROR", str(exc)) from exc
    require_ok(raw_bytes == expected_raw, "RAW_JSON_NOT_CANONICAL", f"non-canonical bytes in {path.name}")
    return parsed, hashlib.sha256(raw_bytes).hexdigest()


def load_strict_canonical_json(path: Path) -> Any:
    parsed, _ = load_strict_canonical_json_with_sha256(path)
    return parsed


def _collect_safe_type_fraction_ids(node: Optional[ast.AST], out: set[int]) -> None:
    if node is None:
        return
    if isinstance(node, ast.Name):
        if node.id == "Fraction":
            out.add(id(node))
        return
    if isinstance(node, ast.Subscript):
        _collect_safe_type_fraction_ids(node.value, out)
        _collect_safe_type_fraction_ids(node.slice, out)
        return
    if isinstance(node, ast.Tuple):
        for elt in node.elts:
            _collect_safe_type_fraction_ids(elt, out)
        return
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):
        _collect_safe_type_fraction_ids(node.left, out)
        _collect_safe_type_fraction_ids(node.right, out)


def verify_pure_q_ast(source_text: str) -> None:
    try:
        tree = ast.parse(source_text)
    except (SyntaxError, RecursionError, ValueError) as exc:
        raise S159VerifyError("AST_SYNTAX_ERROR", str(exc)) from exc

    allowed_fraction_ids: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            if (isinstance(node.func, ast.Name) and node.func.id == "Fraction") or (
                isinstance(node.func, ast.Attribute) and node.func.attr == "Fraction"
            ):
                allowed_fraction_ids.add(id(node.func))
        elif isinstance(node, ast.arg):
            _collect_safe_type_fraction_ids(node.annotation, allowed_fraction_ids)
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            _collect_safe_type_fraction_ids(node.returns, allowed_fraction_ids)
        elif isinstance(node, ast.AnnAssign):
            _collect_safe_type_fraction_ids(node.annotation, allowed_fraction_ids)

    for node in ast.walk(tree):
        require_ok(not isinstance(node, ast.Div), "AST_DIV_FORBIDDEN", "ast.Div forbidden")
        require_ok(not isinstance(node, ast.FloorDiv), "AST_FLOORDIV_FORBIDDEN", "ast.FloorDiv forbidden")
        require_ok(not isinstance(node, ast.Mod), "AST_MOD_FORBIDDEN", "ast.Mod forbidden")
        require_ok(not isinstance(node, ast.Pow), "AST_POW_FORBIDDEN", "ast.Pow forbidden")
        require_ok(not isinstance(node, ast.Assert), "AST_BARE_ASSERT", "ast.Assert forbidden")
        if isinstance(node, ast.FormattedValue) and node.format_spec is not None:
            require_ok(False, "AST_FORMAT_SPEC", "format specifiers forbidden in pure-Q verifier")
        if isinstance(node, ast.Constant):
            require_ok(
                not (isinstance(node.value, numbers.Complex) and not isinstance(node.value, numbers.Rational)),
                "AST_FLOAT_LITERAL",
                f"literal {node.value!r}",
            )
        if isinstance(node, ast.arg):
            require_ok(node.arg != "Fraction", "AST_FRACTION_SHADOW", "parameter shadowing Fraction forbidden")
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(node.name != "Fraction", "AST_FRACTION_SHADOW", "definition shadowing Fraction forbidden")
        if isinstance(node, ast.ExceptHandler):
            require_ok(node.name != "Fraction", "AST_FRACTION_SHADOW", "except handler shadowing Fraction forbidden")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".", 1)[0]
                require_ok(root_mod not in _FORBIDDEN_AST_IMPORT_MODULES, "AST_FORBIDDEN_IMPORT", alias.name)
                require_ok(alias.asname != "Fraction", "AST_FRACTION_SHADOW", "import alias shadowing Fraction forbidden")
        if isinstance(node, ast.ImportFrom):
            require_ok(node.level == 0 and node.module is not None, "AST_RELATIVE_IMPORT", "relative import forbidden")
            mod = node.module.split(".", 1)[0]
            require_ok(mod not in _FORBIDDEN_AST_FROM_MODULES, "AST_FORBIDDEN_IMPORT", node.module)
            for alias in node.names:
                require_ok(alias.name != "*", "AST_WILDCARD_IMPORT", "wildcard import forbidden")
                require_ok(
                    alias.name not in _FORBIDDEN_AST_NAMES and alias.name not in _FORBIDDEN_AST_ATTRS,
                    "AST_FORBIDDEN_IMPORT",
                    f"{node.module}.{alias.name}",
                )
                require_ok(alias.asname != "Fraction", "AST_FRACTION_SHADOW", "from-import alias shadowing Fraction forbidden")
                if node.module == "fractions":
                    require_ok(alias.name == "Fraction" and alias.asname is None, "AST_FRACTION_ALIAS", alias.name)
        if isinstance(node, ast.Name):
            require_ok(node.id not in _FORBIDDEN_AST_NAMES, "AST_FORBIDDEN_NAME", node.id)
            if node.id == "Fraction":
                require_ok(id(node) in allowed_fraction_ids, "AST_FRACTION_REBIND", "Fraction rebinding forbidden")
        if isinstance(node, ast.Attribute):
            require_ok(node.attr not in _FORBIDDEN_AST_ATTRS, "AST_FORBIDDEN_ATTR", node.attr)
            if node.attr == "Fraction":
                require_ok(id(node) in allowed_fraction_ids, "AST_FRACTION_REBIND", "Fraction rebinding forbidden")
        if isinstance(node, ast.Call):
            if (isinstance(node.func, ast.Name) and node.func.id == "loads") or (
                isinstance(node.func, ast.Attribute) and node.func.attr == "loads"
            ):
                pf_kws = [kw for kw in node.keywords if kw.arg == "parse_float"]
                require_ok(
                    len(pf_kws) == 1
                    and isinstance(pf_kws[0].value, ast.Name)
                    and pf_kws[0].value.id == "_reject_json_float",
                    "AST_JSON_PARSE_FLOAT",
                    "json.loads must pass parse_float=_reject_json_float",
                )
            if (isinstance(node.func, ast.Name) and node.func.id == "Fraction") or (
                isinstance(node.func, ast.Attribute) and node.func.attr == "Fraction"
            ):
                require_ok(len(node.args) == 2 and not node.keywords, "AST_FRACTION_ARGS", "Fraction requires 2 int args")
                for arg in node.args:
                    require_ok(not isinstance(arg, ast.Starred), "AST_FRACTION_STARRED", "Fraction(*args) forbidden")
                    require_ok(
                        not isinstance(arg, ast.JoinedStr)
                        and not (isinstance(arg, ast.Constant) and isinstance(arg.value, (str, bytes))),
                        "AST_FRACTION_STR",
                        "Fraction(str) forbidden",
                    )


def canonical_json_bytes(obj: Any) -> bytes:
    try:
        return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")
    except (TypeError, ValueError) as exc:
        raise S159VerifyError("BAD_JSON", str(exc)) from exc


def canonical_sha256(obj: Any, *, exclude_key: Optional[str] = None) -> str:
    payload = obj if exclude_key is None else {k: v for k, v in obj.items() if k != exclude_key}
    return hashlib.sha256(canonical_json_bytes(payload)).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(_read_regular_bytes_nofollow(path)).hexdigest()


def format_q(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def parse_q(raw: Any, *, code: str = "BAD_RATIONAL") -> Fraction:
    require_ok(isinstance(raw, str) and bool(_Q_STR_RE.match(raw)), code, f"invalid rational: {raw!r}")
    num_s, den_s = raw.split("/", 1)
    num_digits = num_s[1:] if num_s.startswith("-") else num_s
    require_ok(
        len(num_digits) <= _MAX_JSON_INT_DIGITS and len(den_s) <= _MAX_JSON_INT_DIGITS,
        code,
        f"rational exceeds {_MAX_JSON_INT_DIGITS} digits",
    )
    q = Fraction(int(num_s), int(den_s))
    require_ok(format_q(q) == raw, code, f"non-canonical rational: {raw!r}")
    return q


def q_div(a: Fraction, b: Fraction) -> Fraction:
    require_ok(b != Fraction(0, 1), "ZERO_DIV", "division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def contains_any_float(obj: Any) -> bool:
    if isinstance(obj, numbers.Complex) and not isinstance(obj, numbers.Rational):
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
    u = [((i * 19 + 3) & 7) - 4 for i in range(256)]
    h2 = plain_fn(plain_fn(u))
    require_ok(h2 == [256 * x for x in u], "ORACLE_H256_INVOLUTION", "H_256^2 != 256 I")

    y = bent4_fn(u)
    energy_u = sum(x * x for x in u)
    energy_y = sum(v * v for v in y)
    require_ok(energy_y == 256 * energy_u, "ORACLE_PARSEVAL_FAIL", "Parseval mismatch")

    # Known-answer bent4 sign & lane-permutation check across 4 impulses (0, 5, 37, 255)
    for k_src in (0, 5, 37, 255):
        ek = [1 if i == k_src else 0 for i in range(256)]
        yk = bent4_fn(ek)
        lane_k = k_src & 31
        w_k = (k_src >> 5) ^ (lane_k & 7)
        dst_k = (w_k << 5) | lane_k
        sign_k = ((lane_k & 3) & ((lane_k >> 2) & 3)).bit_count() & 1
        exp_k = [1 if (((tok & dst_k).bit_count() ^ sign_k) & 1) == 0 else -1 for tok in range(256)]
        require_ok(yk == exp_k, "ORACLE_BENT4_KAT", f"bent4 KAT mismatch at k={k_src}")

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
    s_ded = syndrome_fn(cw ^ (1 << 2) ^ (1 << 9))
    require_ok(s_ded != 0 and (s_ded & 1) == 0, "ORACLE_DED_DETECT", f"s_ded={s_ded}")
    return {
        "h256_involution_verified": True,
        "bent4_parseval_input_l2_sq": energy_u,
        "bent4_parseval_output_l2_sq": energy_y,
        "monarch1_reach_count": r1,
        "monarch2_full_reach_count": r2,
        "secded_sec_healed": sec_healed,
        "secded_ded_detected": True,
    }


# ============================================================================
# Self-Bound Receipt Verifier (PTXAS + Flagship Results + Kill-Gate Re-Grading)
# ============================================================================

def verify_ptxas_receipt(ptx: Any, *, expected_cu_sha: Optional[str] = None) -> Dict[str, Any]:
    require_ok(isinstance(ptx, dict), "PTXAS_TYPE", "ptxas must be dict")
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
    require_ok(isinstance(ptx["nvcc_version"], str) and len(ptx["nvcc_version"]) > 0, "PTXAS_NVCC", "bad nvcc_version")
    require_ok(ptx["cu_filename"] == HEAD_CU_FILENAME, "PTXAS_CU_FILE", "bad cu_filename")
    cu_sha = ptx["cu_sha256"]
    require_ok(is_hex64(cu_sha), "PTXAS_CU_SHA", "bad cu_sha256")
    if expected_cu_sha is not None:
        require_ok(cu_sha == expected_cu_sha, "PTXAS_CU_SHA_DISK", "cu_sha256 disk mismatch")

    kernels = ptx["kernels"]
    require_ok(isinstance(kernels, dict) and len(kernels) == 1, "PTXAS_KERNELS", "expected 1 kernel")
    require_ok(frozenset(kernels.keys()) == _EXPECTED_KERNEL_SYMBOLS, "PTXAS_REQUIRED_SYMBOLS", "symbols mismatch")

    nonzero = 0
    for name, st in kernels.items():
        require_ok(isinstance(st, dict) and frozenset(st.keys()) == _KERNEL_STAT_KEYS, "PTXAS_KSTAT", name)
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
            name,
        )
    require_ok(
        ptx["total_kernels"] == 1
        and ptx["zero_spill_kernels"] == 1
        and ptx["nonzero_spill_kernels"] == 0
        and nonzero == 0,
        "PTXAS_SPILL_FAIL",
        f"nonzero={nonzero}",
    )
    return ptx


def _verify_eval_row(row: Any, *, code: str) -> Tuple[Fraction, Fraction, Fraction]:
    require_ok(
        isinstance(row, dict)
        and frozenset(row.keys()) == _EVAL_ROW_KEYS
        and is_strict_int(row["step"])
        and row["step"] > 0
        and is_strict_int(row["tokens_seen"])
        and row["tokens_seen"] == row["step"] * 32768,
        code,
        "bad eval row",
    )
    q512 = parse_q(row["eval_bpb_t512_q"], code=code)
    q2048 = parse_q(row["eval_bpb_t2048_tail512_q"], code=code)
    q8192 = parse_q(row["eval_bpb_t8192_tail1024_q"], code=code)
    q8192_bf = parse_q(row["eval_bpb_t8192_bf16_q"], code=code)
    qdiff = parse_q(row["fp16_quant_bpb_diff_t8192_q"], code=code)
    require_ok(
        q512 > Fraction(0, 1)
        and q2048 > Fraction(0, 1)
        and q8192 > Fraction(0, 1)
        and q8192_bf > Fraction(0, 1)
        and qdiff == abs(q8192 - q8192_bf),
        code,
        "eval bpb invariant failed",
    )
    return q512, q2048, q8192


def verify_results_receipt(
    res: Any,
    ptx: Dict[str, Any],
    *,
    expected_prereg_sha: Optional[str] = None,
) -> Dict[str, Any]:
    require_ok(isinstance(res, dict), "RESULTS_TYPE", "results must be dict")
    require_ok(res.get("schema") == SCHEMA_RESULTS, "RESULTS_SCHEMA", "bad schema")
    require_ok(res.get("protocol_id") == "PREREG-S159", "RESULTS_PROTOCOL", "bad protocol_id")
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
        isinstance(hw, dict)
        and frozenset(hw.keys()) == _HARDWARE_KEYS
        and isinstance(hw["device"], str)
        and len(hw["device"]) > 0
        and hw["sm"] == "8.6"
        and hw["nvcc_version"] == ptx["nvcc_version"],
        "RESULTS_HARDWARE",
        "invalid hardware",
    )

    sb = res["source_bindings"]
    require_ok(
        isinstance(sb, dict)
        and frozenset(sb.keys()) == _SOURCE_BINDINGS_KEYS
        and sb["head_cu_filename"] == HEAD_CU_FILENAME
        and sb["ptxas_receipt_filename"] == PTXAS_FILENAME
        and sb["head_cu_sha256"] == ptx["cu_sha256"]
        and sb["ptxas_receipt_sha256"] == ptx["receipt_sha256"],
        "RESULTS_BINDINGS",
        "invalid source_bindings",
    )

    corp = res["corpus"]
    require_ok(
        isinstance(corp, dict)
        and frozenset(corp.keys()) == _CORPUS_KEYS
        and is_hex64(corp["manifest_sha256"])
        and is_hex64(corp["train_sha256"])
        and is_hex64(corp["eval_sha256"])
        and is_strict_int(corp["train_bytes"])
        and corp["train_bytes"] == 18402047
        and is_strict_int(corp["eval_bytes"])
        and corp["eval_bytes"] == 2927192
        and corp["strict_sha256_doc_overlap_count"] == 0,
        "RESULTS_CORPUS",
        "invalid corpus block",
    )

    refs = res["reference_baselines"]
    require_ok(isinstance(refs, dict) and frozenset(refs.keys()) == _REF_BASELINES_KEYS, "RESULTS_REFS", "bad reference_baselines")
    r0 = refs["Row0_RoPE_nGPT"]
    r3 = refs["Row3_HoloSphereV3"]
    require_ok(
        isinstance(r0, dict)
        and frozenset(r0.keys()) == _ROW0_KEYS
        and r0["eval_bpb_t512_q"] == REF_ROW0_T512_Q
        and r0["eval_bpb_t2048_tail512_q"] == REF_ROW0_T2048_Q
        and r0["eval_bpb_t8192_tail1024_q"] == REF_ROW0_T8192_Q
        and r0["input_embedding_params"] == 133120
        and r0["total_params"] == 15414273,
        "RESULTS_REF_ROW0",
        "Row0 pinned reference mismatch",
    )
    require_ok(
        isinstance(r3, dict)
        and frozenset(r3.keys()) == _ROW3_KEYS
        and r3["eval_bpb_t512_q"] == REF_ROW3_T512_Q
        and r3["eval_bpb_t2048_tail512_q"] == REF_ROW3_T2048_Q
        and r3["eval_bpb_t8192_tail1024_q"] == REF_ROW3_T8192_Q
        and r3["input_embedding_params"] == 0
        and r3["output_head_params"] == 133121
        and r3["total_params"] == 15234817,
        "RESULTS_REF_ROW3",
        "Row3 pinned reference mismatch",
    )

    v4 = res["holosphere_v4_flagship"]
    require_ok(isinstance(v4, dict) and frozenset(v4.keys()) == _V4_FLAGSHIP_KEYS, "RESULTS_V4_KEYS", "bad holosphere_v4_flagship")
    require_ok(
        v4["d_model"] == 512
        and v4["d_ff"] == 800
        and v4["n_heads"] == 16
        and v4["n_layers"] == 6
        and v4["vocab_out"] == 256
        and v4["input_vocab_size"] == 260
        and v4["input_embedding_params"] == 0
        and v4["causal_byte_conv_params"] == 2048
        and v4["head_params"] == 8448
        and v4["head_fp16_bytes"] == 16896
        and v4["hbm_input_vocab_bytes"] == 0
        and v4["hbm_output_vocab_bytes"] == 0
        and v4["total_params"] == 15110144
        and v4["steps"] == 600
        and v4["batch_size"] == 4
        and v4["seq_len"] == 8192
        and v4["total_train_tokens"] == 19660800
        and v4["seed"] == 2026
        and v4["ef_last_step_a16_tensors"] == 54,
        "RESULTS_V4_SPEC",
        "bad V4 flagship spec",
    )
    peak_lr = parse_q(v4["peak_lr_q"], code="RESULTS_V4_Q")
    h256_err = parse_q(v4["h256_ortho_fp64_max_err_q"], code="RESULTS_V4_Q")
    head_par = parse_q(v4["head_sm86_pretrain_parity_max_err_q"], code="RESULTS_V4_Q")
    w_pure = parse_q(v4["train_wall_pure_s_q"], code="RESULTS_V4_Q")
    w_tot = parse_q(v4["train_wall_total_s_q"], code="RESULTS_V4_Q")
    tr_tps = parse_q(v4["train_tok_per_s_q"], code="RESULTS_V4_Q")
    pf_tps = parse_q(v4["prefill_b1_t8192_tok_per_s_q"], code="RESULTS_V4_Q")
    peak_mib = parse_q(v4["peak_vram_allocated_mib_q"], code="RESULTS_V4_Q")
    ef_ratio = parse_q(v4["ef_last_step_max_ef_over_s_q"], code="RESULTS_V4_Q")
    require_ok(
        peak_lr == Fraction(1, 1000)
        and Fraction(0, 1) <= h256_err <= Fraction(1, 100000000000)
        and Fraction(0, 1) <= head_par < Fraction(1, 100000)
        and w_pure > Fraction(0, 1)
        and w_tot >= w_pure
        and tr_tps > Fraction(0, 1)
        and pf_tps > Fraction(0, 1)
        and peak_mib > Fraction(0, 1)
        and v4["under_6_5_gib"] is (peak_mib < Fraction(6656, 1))
        and Fraction(0, 1) <= ef_ratio <= Fraction(2, 1),
        "RESULTS_V4_BOUNDS",
        "V4 numeric bounds failed",
    )

    ev_hist = v4["eval_history"]
    require_ok(isinstance(ev_hist, list) and len(ev_hist) == 3, "RESULTS_EVAL_HIST", "expected 3 eval checkpoints")
    best_t8192_row: Optional[Dict[str, Any]] = None
    best_t8192_val: Optional[Fraction] = None
    for row in ev_hist:
        _, _, q8192_r = _verify_eval_row(row, code="RESULTS_EVAL_ROW")
        if best_t8192_val is None or q8192_r < best_t8192_val:
            best_t8192_val = q8192_r
            best_t8192_row = row
    v4_512, v4_2048, v4_8192 = _verify_eval_row(v4["best_eval"], code="RESULTS_BEST_EVAL")
    require_ok(v4["best_eval"] == best_t8192_row, "RESULTS_BEST_MISMATCH", "best_eval must match lowest T8192 in eval_history")

    tr_curve = v4["train_curve"]
    require_ok(isinstance(tr_curve, list) and len(tr_curve) == 8, "RESULTS_TRAIN_CURVE", "expected 8 train curve points")
    for tc in tr_curve:
        require_ok(
            isinstance(tc, dict)
            and frozenset(tc.keys()) == _TRAIN_ROW_KEYS
            and is_strict_int(tc["step"])
            and tc["step"] > 0
            and parse_q(tc["lr_q"], code="RESULTS_TRAIN_ROW") > Fraction(0, 1)
            and parse_q(tc["train_bpb_q"], code="RESULTS_TRAIN_ROW") > Fraction(0, 1),
            "RESULTS_TRAIN_ROW",
            "bad train_curve entry",
        )

    cmp_b = res["comparisons"]
    require_ok(isinstance(cmp_b, dict) and frozenset(cmp_b.keys()) == _COMPARISON_KEYS, "RESULTS_CMP_KEYS", "bad comparisons")
    lift_512 = parse_q(REF_ROW0_T512_Q) - v4_512
    lift_2048 = parse_q(REF_ROW0_T2048_Q) - v4_2048
    lift_8192 = parse_q(REF_ROW0_T8192_Q) - v4_8192
    gap_512 = v4_512 - parse_q(REF_ROW3_T512_Q)
    gap_2048 = v4_2048 - parse_q(REF_ROW3_T2048_Q)
    gap_8192 = v4_8192 - parse_q(REF_ROW3_T8192_Q)
    require_ok(
        parse_q(cmp_b["row0_minus_v4_t512_q"]) == lift_512
        and parse_q(cmp_b["row0_minus_v4_t2048_q"]) == lift_2048
        and parse_q(cmp_b["row0_minus_v4_t8192_q"]) == lift_8192
        and parse_q(cmp_b["v4_minus_row3_t512_q"]) == gap_512
        and parse_q(cmp_b["v4_minus_row3_t2048_q"]) == gap_2048
        and parse_q(cmp_b["v4_minus_row3_t8192_q"]) == gap_8192,
        "RESULTS_CMP_MISMATCH",
        "recomputed comparisons mismatch",
    )

    exp = res["sop13_export_and_secded"]
    require_ok(isinstance(exp, dict) and frozenset(exp.keys()) == _EXPORT_KEYS, "RESULTS_EXPORT_KEYS", "bad sop13_export_and_secded")
    ste_err = parse_q(exp["max_ste_dequant_abs_err_q"], code="RESULTS_EXPORT_Q")
    exp_err = parse_q(exp["export_max_logit_abs_err_q"], code="RESULTS_EXPORT_Q")
    require_ok(
        exp["staging_dir_name"] == "holosphere-v4-monarch2-sm86-15m"
        and exp["saved_outside_expedition"] is True
        and exp["hf_uploaded"] is False
        and is_strict_int(exp["model_safetensors_bytes"])
        and exp["model_safetensors_bytes"] > 0
        and is_hex64(exp["model_safetensors_sha256"])
        and is_hex64(exp["hf_config_sha256"])
        and is_hex64(exp["hf_verification_receipt_sha256"])
        and exp["hf_leak_hits"] == 0
        and is_strict_int(exp["packed_a16_layers"])
        and is_strict_int(exp["total_a16_blocks"])
        and is_strict_int(exp["packed_a16_bytes"])
        and exp["packed_a16_bytes"] > 0
        and is_strict_int(exp["export_syndrome_errors"])
        and exp["export_syndrome_errors"] >= 0
        and is_strict_int(exp["reload_syndrome_errors"])
        and exp["reload_syndrome_errors"] >= 0
        and Fraction(0, 1) <= ste_err < Fraction(1, 1000000)
        and exp_err >= Fraction(0, 1)
        and isinstance(exp["export_greedy_match_64_of_64"], bool),
        "RESULTS_EXPORT_VALS",
        "invalid sop13_export_and_secded values",
    )

    sm86 = res["live_sm86_e2e_verification"]
    require_ok(isinstance(sm86, dict) and frozenset(sm86.keys()) == _SM86_KEYS, "RESULTS_SM86_KEYS", "bad live_sm86_e2e_verification")
    sm86_err = parse_q(sm86["sm86_max_logit_abs_err_q"], code="RESULTS_SM86_Q")
    sec16_err = parse_q(sm86["sec16_logit_max_abs_err_q"], code="RESULTS_SM86_Q")
    rb_diff = parse_q(sm86["rollback_state_max_abs_diff_q"], code="RESULTS_SM86_Q")
    raw_us = parse_q(sm86["raw_decode_us_per_tok_q"], code="RESULTS_SM86_Q")
    raw_tps = parse_q(sm86["raw_decode_tok_per_s_q"], code="RESULTS_SM86_Q")
    gr_us = parse_q(sm86["cuda_graph_decode_us_per_tok_q"], code="RESULTS_SM86_Q")
    gr_tps = parse_q(sm86["cuda_graph_decode_tok_per_s_q"], code="RESULTS_SM86_Q")
    require_ok(
        sm86_err >= Fraction(0, 1)
        and isinstance(sm86["sm86_greedy_match_64_of_64"], bool)
        and is_strict_int(sm86["clean_canary_sec"])
        and sm86["clean_canary_sec"] >= 0
        and is_strict_int(sm86["clean_canary_ded"])
        and sm86["clean_canary_ded"] >= 0
        and sm86["sec16_injected_faults"] == 16
        and sec16_err >= Fraction(0, 1)
        and isinstance(sm86["sec16_tokens_bit_exact_32_of_32"], bool)
        and is_strict_int(sm86["sec16_live_sys_canary_sec"])
        and sm86["sec16_live_sys_canary_sec"] >= 0
        and is_strict_int(sm86["sec16_live_sys_canary_ded"])
        and sm86["sec16_live_sys_canary_ded"] >= 0
        and isinstance(sm86["razor_tier1_action"], str)
        and is_strict_int(sm86["ded_detected_step"])
        and is_strict_int(sm86["ded_live_sys_canary_ded"])
        and is_strict_int(sm86["weft_pi16_bytes"])
        and is_hex64(sm86["weft_pi16_sha256"])
        and isinstance(sm86["razor_tier2_action"], str)
        and is_strict_int(sm86["razor_ded_latch_epochs"])
        and rb_diff >= Fraction(0, 1)
        and isinstance(sm86["recovered_tokens_bit_exact_64_of_64"], bool)
        and raw_us > Fraction(0, 1)
        and raw_tps == q_div(Fraction(1000000, 1), raw_us)
        and gr_us > Fraction(0, 1)
        and gr_tps == q_div(Fraction(1000000, 1), gr_us)
        and isinstance(sm86["sample_prompt"], str)
        and len(sm86["sample_prompt"]) > 0
        and isinstance(sm86["sample_generated_ids_16"], list)
        and len(sm86["sample_generated_ids_16"]) == 16
        and all(is_strict_int(t) and 0 <= t < 256 for t in sm86["sample_generated_ids_16"])
        and isinstance(sm86["sample_generated_hex"], str)
        and bool(_HEX_EVEN_RE.match(sm86["sample_generated_hex"])),
        "RESULTS_SM86_VALS",
        "invalid live_sm86_e2e_verification values",
    )

    g1_calc = (
        lift_512 >= Fraction(1, 2)
        and lift_2048 >= Fraction(1, 2)
        and lift_8192 >= Fraction(1, 2)
        and gap_8192 <= Fraction(1, 4)
        and peak_mib < Fraction(6656, 1)
    )
    g2_calc = (
        ptx["nonzero_spill_kernels"] == 0
        and ptx["total_kernels"] == 1
        and exp["packed_a16_layers"] == 54
        and exp["total_a16_blocks"] == 936960
        and exp["export_syndrome_errors"] == 0
        and exp["reload_syndrome_errors"] == 0
        and exp_err < Fraction(1, 10000)
        and exp["export_greedy_match_64_of_64"] is True
        and sm86_err < Fraction(1, 10000)
        and sm86["sm86_greedy_match_64_of_64"] is True
        and sm86["clean_canary_sec"] == 0
        and sm86["clean_canary_ded"] == 0
        and sec16_err == Fraction(0, 1)
        and sm86["sec16_tokens_bit_exact_32_of_32"] is True
        and sm86["sec16_live_sys_canary_sec"] == 512
        and sm86["sec16_live_sys_canary_ded"] == 0
        and sm86["razor_tier1_action"] == "TIER1_SEC_INLINE_HEALED_MARGIN_UP"
        and sm86["ded_detected_step"] == 40
        and sm86["ded_live_sys_canary_ded"] == 1
        and sm86["weft_pi16_bytes"] == 16
        and sm86["razor_tier2_action"] == "TIER2_DED_ROLLBACK_AND_MARGIN_UP"
        and sm86["razor_ded_latch_epochs"] == 64
        and rb_diff == Fraction(0, 1)
        and sm86["recovered_tokens_bit_exact_64_of_64"] is True
    )
    gates = res["gates"]
    require_ok(
        isinstance(gates, dict)
        and frozenset(gates.keys()) == _GATES_KEYS
        and gates["G1_flagship_quality"] is g1_calc
        and gates["G2_a16_secded_export_and_rollback"] is g2_calc,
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
    self_src = _read_regular_bytes_nofollow(Path(__file__).absolute()).decode("utf-8")
    verify_pure_q_ast(self_src)
    prereg_path = track_dir.joinpath(PREREG_FILENAME)
    head_cu_path = track_dir.joinpath(HEAD_CU_FILENAME)
    ptx_path = track_dir.joinpath(PTXAS_FILENAME)
    res_path = track_dir.joinpath(RESULTS_FILENAME)

    prereg_sha = sha256_file(prereg_path)
    head_cu_sha = sha256_file(head_cu_path)
    ptx, ptx_file_sha = load_strict_canonical_json_with_sha256(ptx_path)
    res, res_file_sha = load_strict_canonical_json_with_sha256(res_path)

    verify_ptxas_receipt(ptx, expected_cu_sha=head_cu_sha)
    verify_results_receipt(res, ptx, expected_prereg_sha=prereg_sha)
    oracles = verify_holosphere_v4_oracles()

    summary: Dict[str, Any] = {
        "schema": SCHEMA_VERIFY,
        "energy_power_status": ENERGY_POLICY_STATUS,
        "status": "PASS",
        "verdict": res["verdict"],
        "gates": res["gates"],
        "prereg_sha256": prereg_sha,
        "head_cu_sha256": head_cu_sha,
        "ptxas_file_sha256": ptx_file_sha,
        "results_file_sha256": res_file_sha,
        "ptxas_receipt_sha256": ptx["receipt_sha256"],
        "result_sha256": res["result_sha256"],
        "holosphere_v4_oracles": oracles,
    }
    summary["summary_sha256"] = canonical_sha256(summary)
    return summary


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Pure-Q / Pure-Z Verifier for Track S159 Flagship 15M HoloSphere-V4")
    parser.add_argument("--check", action="store_true", help="Verify on-disk receipts and oracles")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON summary")
    parser.add_argument("--track-dir", type=str, default=None, help="Override track directory")
    parser.add_argument("--require-verdict", type=str, default=None, help="Fail closed unless verdict matches")
    args = parser.parse_args(argv)

    tdir = Path(args.track_dir) if args.track_dir is not None else Path(__file__).absolute().parent
    try:
        summary = verify_on_disk(tdir)
        if args.require_verdict is not None:
            require_ok(
                summary["verdict"] == args.require_verdict,
                "VERDICT_REQUIREMENT_FAILED",
                f"expected={args.require_verdict} got={summary['verdict']}",
            )
    except S159VerifyError as exc:
        sys.stderr.write(json.dumps({"status": "ERROR", "code": exc.code, "message": exc.message}, sort_keys=True) + "\n")
        return 2
    except (OSError, UnicodeDecodeError, RecursionError) as exc:
        sys.stderr.write(json.dumps({"status": "ERROR", "code": "RUNTIME_ERROR", "message": str(exc)}, sort_keys=True) + "\n")
        return 2

    if args.json:
        sys.stdout.write(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    else:
        sys.stdout.write(f"PASS {summary['verdict']} result_sha256={summary['result_sha256']}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
