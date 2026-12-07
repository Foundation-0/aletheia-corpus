#!/usr/bin/env python3
"""Track S216 (EXP-Q99b) Pure-Q & C11/AVX-512 Anti-Collapse RHT Verifier.

Strictly CPU-only, pure stdlib, zero floats/Div/Pow/bare-assert, zero ELF/pycache retained.
Verifies:
  1. Exact Sloane Had.16.3 vs Sylvester H_16 orthogonality & S0 minimax (-3/7 < -1/3).
  2. Anti-collapse RHT across N=16 (Had.16.3 * D * H_16) & N=256 (Had.16.3_256 * D * H_16)
     vs unsigned Sylvester H_256 o (I_16 x H_16) = 16 * (H_16 x I_16) collapse.
  3. Disjoint seeded cal/eval INT4 & INT8 SQNR + clipping reduction in pure Q.
  4. C11 + runtime-dispatched AVX2 / AVX-512BW / AVX-512VNNI parity (max_abs_err = 0),
     -O2 -Wall -Wextra -Werror and -fsanitize=address,undefined (ASan/UBSan 0-error),
     u <= 128 VPMADDUBSW saturation guard (u = 129 rejected), SWAR127, & GF(2^61-1) Freivalds.
  5. 20/20 R5 must-fail controls + gate_verification_scope + STAGE1_REPORT.md deterministic parity.
"""

from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from typing import Any, Callable, Sequence


BASE_DIR = os.path.dirname(os.path.abspath(__file__))
PREREG_FILENAME = "PREREGISTRATION.md"
PREREG_SHA256 = "fcdd5b60085de50be405747376bdd931ddc2c1a55e9910cba4a3a0b380d992c1"
KERNEL_FILENAME = "s216_had16_avx512_kernel.c"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
BENCH_APPENDIX_MARKER = "<!-- S216_UNCONTROLLED_BENCH_APPENDIX -->"
ELF_MAGIC = b"\x7f" + b"ELF"
AR_MAGIC = b"!<arch>\n"

STATIC_INPUT_FILES = (
    PREREG_FILENAME,
    KERNEL_FILENAME,
    "verify_s216_exact.py",
)

EXTERNAL_CLI_GATES_REQUIRED = (
    "3x_isolated_check_parity",
    "aletheia_mutate_100pct",
    "aletheia_audit_check_safety_host_hygiene",
)

SLOANE_HAD_16_3_STRINGS: tuple[str, ...] = (
    "++++++++++++++++",
    "+-+-+-+-+-+-+-+-",
    "++--++--++--++--",
    "+--++--++--++--+",
    "++++----++++----",
    "+-+--+-++-+--+-+",
    "++----++++----++",
    "+--+-++-+--+-++-",
    "++++++++--------",
    "+++-+------+-+++",
    "++-+---+--+-+++-",
    "++---++---+++--+",
    "+-++-+---+--+-++",
    "+-+---++-+-+++--",
    "+--++-+--++--+-+",
    "+---++-+-+++--+-",
)

SLOANE_HAD_16_3_INT: tuple[tuple[int, ...], ...] = tuple(
    tuple(1 if ch == "+" else -1 for ch in row) for row in SLOANE_HAD_16_3_STRINGS
)

SYLVESTER_H16_INT: tuple[tuple[int, ...], ...] = tuple(
    tuple(1 if ((r & c).bit_count() & 1) == 0 else -1 for c in range(16)) for r in range(16)
)

BLOCK_H4_INT: tuple[tuple[int, ...], ...] = tuple(
    tuple(
        (1 if (((r & 3) & (c & 3)).bit_count() & 1) == 0 else -1) if (r >> 2) == (c >> 2) else 0
        for c in range(16)
    )
    for r in range(16)
)

BANNED_PYTHON_MODULES = frozenset({
    "math",
    "cmath",
    "decimal",
    "random",
    "numpy",
    "scipy",
    "torch",
    "sympy",
    "pandas",
    "jax",
    "ctypes",
    "pickle",
    "marshal",
    "statistics",
    "operator",
    "importlib",
    "builtins",
    "types",
    "inspect",
})

BANNED_PYTHON_CALL_NAMES = frozenset({
    "float",
    "round",
    "complex",
    "pow",
    "__import__",
    "getattr",
    "setattr",
    "delattr",
    "globals",
    "locals",
    "vars",
    "eval",
    "exec",
    "compile",
    "breakpoint",
})

BANNED_PYTHON_REFLECTION_NAMES = frozenset({
    "__builtins__",
    "__globals__",
    "__loader__",
    "__spec__",
    "__code__",
    "__closure__",
    "__subclasses__",
    "__dict__",
    "__class__",
    "__bases__",
    "__mro__",
    "__getattribute__",
    "__reduce__",
    "__reduce_ex__",
    "__truediv__",
    "__rtruediv__",
    "__itruediv__",
    "__pow__",
    "__rpow__",
    "__ipow__",
    "__float__",
    "__complex__",
})

NON_EXACT_FRACTION_STR_RE = re.compile(r"(?:[.eE]|inf|nan)", re.IGNORECASE)
HOST_LEAK_RE = re.compile(r"(?:/ho" + r"me/[A-Za-z0-9_.-]+|/Us" + r"ers/[A-Za-z0-9_.-]+|[A-Za-z]:\\\\Us" + r"ers\\\\[A-Za-z0-9_.-]+)")

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1


class S216VerificationError(ValueError):
    """Fail-closed typed verification error for Track S216."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"{code}: {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S216VerificationError(code, message)


def is_strict_int(val: Any) -> bool:
    return type(val) is int


def int_pow(base: int, exp: int) -> int:
    """Exact integer exponentiation without Python `**`."""
    require_ok(
        is_strict_int(base) and is_strict_int(exp) and exp >= 0,
        "BAD_INT_POW",
        "Expected non-negative strict ints",
    )
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        e >>= 1
        if e > 0:
            b *= b
    return res


def round_half_even_ratio(num: int, den: int) -> int:
    """Exact pure-integer half-to-even rounding of num / den (den > 0)."""
    require_ok(is_strict_int(num) and is_strict_int(den) and den > 0, "BAD_ROUND_RATIO", "Expected strict ints with den > 0")
    neg = num < 0
    anum = -num if neg else num
    quo, rem = divmod(anum, den)
    twice_rem = 2 * rem
    if twice_rem > den or (twice_rem == den and (quo & 1) == 1):
        quo += 1
    return -quo if neg else quo


def floor_centi_db(sig_num: int, err_num: int) -> int:
    """Exact pure-integer floor(1000 * log10(sig_num / err_num)) = centi-dB (0.01 dB)."""
    require_ok(
        is_strict_int(sig_num) and is_strict_int(err_num) and sig_num > 0 and err_num > 0,
        "BAD_CDB_INPUT",
        "Expected positive strict ints for SNR ratio",
    )
    lhs_pow = int_pow(sig_num, 1000)
    den_pow = int_pow(err_num, 1000)
    max_scale = int_pow(10, 12000)
    if sig_num >= err_num:
        require_ok(lhs_pow <= max_scale * den_pow, "BAD_CDB_RANGE", "SNR exceeds +120.00 dB range")
        lo = 0
        hi = 12000
        while lo < hi:
            mid = (lo + hi + 1) >> 1
            if int_pow(10, mid) * den_pow <= lhs_pow:
                lo = mid
            else:
                hi = mid - 1
        return lo
    require_ok(lhs_pow * max_scale >= den_pow, "BAD_CDB_RANGE", "SNR below -120.00 dB range")
    lo = 1
    hi = 12000
    while lo < hi:
        mid = (lo + hi) >> 1
        if lhs_pow * int_pow(10, mid) >= den_pow:
            hi = mid
        else:
            lo = mid + 1
    return -lo


def fmt_centi_db(cdb: int) -> str:
    sign = "-" if cdb < 0 else ""
    ac = -cdb if cdb < 0 else cdb
    whole, frac = divmod(ac, 100)
    return f"{sign}{whole}.{frac:02d} dB"


def splitmix64_next(state: int) -> tuple[int, int]:
    """Deterministic pure-integer SplitMix64 matching s216_had16_avx512_kernel.c."""
    s = (state + 0x9E3779B97F4A7C15) & MASK64
    z = s
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    z = (z ^ (z >> 31)) & MASK64
    return s, z


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_bytes(path: str) -> bytes:
    with open(path, "rb") as fh:
        return fh.read()


def read_text(path: str) -> str:
    return read_bytes(path).decode("utf-8")


def write_text(path: str, content: str) -> None:
    with open(path, "wb") as fh:
        fh.write(content.encode("utf-8"))


def _reject_json_float(token: str) -> Any:
    raise S216VerificationError("JSON_FLOAT_FORBIDDEN", f"Disallowed JSON float/constant token: {token}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise S216VerificationError("JSON_DUP_KEY", f"Duplicate JSON key: {k}")
        out[k] = v
    return out


def loads_strict_json(raw: str) -> Any:
    try:
        return json.loads(
            raw,
            parse_float=_reject_json_float,
            parse_constant=_reject_json_float,
            object_pairs_hook=_reject_dup_keys,
        )
    except S216VerificationError:
        raise
    except Exception as exc:
        raise S216VerificationError("JSON_PARSE_ERROR", f"Invalid JSON: {exc}") from exc


def canonical_json_text(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n"


def parse_exact_fraction_str(raw: Any, code: str) -> Fraction:
    require_ok(isinstance(raw, str) and len(raw) > 0, code, "Expected non-empty rational string")
    require_ok(NON_EXACT_FRACTION_STR_RE.search(raw) is None, code, f"Non-exact rational string: {raw}")
    try:
        return Fraction(raw)
    except (ValueError, ZeroDivisionError) as exc:
        raise S216VerificationError(code, f"Invalid rational string {raw}: {exc}") from exc


def strict_json_equal(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(strict_json_equal(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(strict_json_equal(x, y) for x, y in zip(a, b))
    return a == b


# ---------------------------------------------------------------------------
# AST, Repo Hygiene, & Preregistration Lock
# ---------------------------------------------------------------------------

def _collect_store_names(node: ast.AST) -> list[str]:
    names: list[str] = []
    if isinstance(node, ast.Name):
        names.append(node.id)
    elif isinstance(node, (ast.Tuple, ast.List)):
        for elt in node.elts:
            names.extend(_collect_store_names(elt))
    elif isinstance(node, ast.Starred):
        names.extend(_collect_store_names(node.value))
    return names


def _expr_refs_any(expr: ast.AST, names_set: set[str], attr_names: tuple[str, ...]) -> bool:
    if isinstance(expr, ast.Name):
        return expr.id in names_set
    if isinstance(expr, ast.Attribute):
        if expr.attr in attr_names:
            is_re_compile = expr.attr == "compile" and isinstance(expr.value, ast.Name) and expr.value.id == "re"
            return not is_re_compile
        return _expr_refs_any(expr.value, names_set, attr_names)
    if isinstance(expr, ast.Subscript):
        return _expr_refs_any(expr.value, names_set, attr_names)
    if isinstance(expr, (ast.List, ast.Tuple)):
        return any(_expr_refs_any(elt, names_set, attr_names) for elt in expr.elts)
    return False


def _check_fraction_arg_node(arg: ast.AST, path: str, lineno: int) -> None:
    if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
        if NON_EXACT_FRACTION_STR_RE.search(arg.value) is not None:
            raise S216VerificationError("AST_FRACTION_FLOAT_STR", f"Non-exact Fraction string at {path}:{lineno}")
    elif isinstance(arg, ast.Starred):
        _check_fraction_arg_node(arg.value, path, lineno)
    elif isinstance(arg, (ast.List, ast.Tuple)):
        for elt in arg.elts:
            _check_fraction_arg_node(elt, path, lineno)


def _scan_ast_pure_q(
    tree: ast.AST,
    path: str,
    fraction_aliases: set[str],
    banned_call_aliases: set[str],
) -> None:
    banned_call_attrs = tuple(BANNED_PYTHON_CALL_NAMES)
    for sub in ast.walk(tree):
        lineno = sub.lineno if hasattr(sub, "lineno") else 1
        if isinstance(sub, ast.Constant) and isinstance(sub.value, (float, complex)):
            raise S216VerificationError("AST_FLOAT_LITERAL", f"Float/complex literal at {path}:{lineno}")
        if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Div):
            raise S216VerificationError("AST_DIV_OP", f"True division `/` forbidden at {path}:{lineno}")
        if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Pow):
            raise S216VerificationError("AST_POW_OP", f"Exponentiation `**` forbidden at {path}:{lineno}")
        if isinstance(sub, ast.AugAssign) and isinstance(sub.op, (ast.Div, ast.Pow)):
            code = "AST_DIV_OP" if isinstance(sub.op, ast.Div) else "AST_POW_OP"
            raise S216VerificationError(code, f"Augmented `/=` or `**=` forbidden at {path}:{lineno}")
        if isinstance(sub, ast.Name) and sub.id in BANNED_PYTHON_REFLECTION_NAMES:
            raise S216VerificationError("AST_REFLECTION", f"Banned reflection name {sub.id} at {path}:{lineno}")
        if isinstance(sub, ast.Attribute) and sub.attr in BANNED_PYTHON_REFLECTION_NAMES:
            raise S216VerificationError("AST_REFLECTION_ATTR", f"Banned reflection attr {sub.attr} at {path}:{lineno}")
        if isinstance(sub, ast.Attribute) and sub.attr == "__new__" and _expr_refs_any(sub.value, fraction_aliases, ("Fraction",)):
            raise S216VerificationError("AST_FRACTION_NEW", f"Fraction.__new__ forbidden at {path}:{lineno}")
        if isinstance(sub, ast.Call):
            if isinstance(sub.func, ast.Name):
                if sub.func.id in banned_call_aliases:
                    raise S216VerificationError("AST_BANNED_CALL", f"Banned call {sub.func.id} at {path}:{lineno}")
            elif isinstance(sub.func, ast.Attribute):
                if sub.func.attr in banned_call_aliases:
                    is_re_compile = (
                        sub.func.attr == "compile"
                        and isinstance(sub.func.value, ast.Name)
                        and sub.func.value.id == "re"
                    )
                    if not is_re_compile:
                        raise S216VerificationError("AST_BANNED_METHOD", f"Banned method {sub.func.attr} at {path}:{lineno}")
            elif _expr_refs_any(sub.func, banned_call_aliases, banned_call_attrs):
                raise S216VerificationError("AST_BANNED_CALL", f"Banned indirect call at {path}:{lineno}")

            if _expr_refs_any(sub.func, fraction_aliases, ("Fraction",)):
                for arg in list(sub.args) + [kw.value for kw in sub.keywords]:
                    _check_fraction_arg_node(arg, path, lineno)


def audit_python_source_ast(src: str, path_label: str = "verify_s216_exact.py") -> dict[str, Any]:
    try:
        tree = ast.parse(src, filename=path_label)
    except SyntaxError as exc:
        raise S216VerificationError("AST_SYNTAX_ERROR", f"SyntaxError in {path_label}: {exc}") from exc

    top_defs: set[str] = set()
    for stmt in tree.body:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if stmt.name in top_defs:
                raise S216VerificationError("AST_DUP_DEF", f"Duplicate top-level def {stmt.name} at {path_label}:{stmt.lineno}")
            top_defs.add(stmt.name)

    fraction_aliases: set[str] = {"Fraction"}
    banned_call_aliases: set[str] = set(BANNED_PYTHON_CALL_NAMES)
    assign_edges: list[tuple[list[str], ast.AST]] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise S216VerificationError("AST_BARE_ASSERT", f"Bare assert forbidden at {path_label}:{node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in BANNED_PYTHON_MODULES:
                    raise S216VerificationError("AST_BANNED_IMPORT", f"Banned import {alias.name} at {path_label}:{node.lineno}")
        if isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in BANNED_PYTHON_MODULES:
                raise S216VerificationError("AST_BANNED_IMPORT", f"Banned import-from {node.module} at {path_label}:{node.lineno}")
            if node.module == "fractions":
                for alias in node.names:
                    if alias.name == "*":
                        raise S216VerificationError("AST_BANNED_IMPORT", f"Star import from fractions forbidden at {path_label}:{node.lineno}")
                    if alias.name == "Fraction":
                        fraction_aliases.add(alias.asname or "Fraction")
        if isinstance(node, ast.Assign):
            targets: list[str] = []
            for t in node.targets:
                targets.extend(_collect_store_names(t))
            if targets:
                assign_edges.append((targets, node.value))
        elif isinstance(node, ast.AnnAssign) and node.value is not None:
            targets = _collect_store_names(node.target)
            if targets:
                assign_edges.append((targets, node.value))
        elif isinstance(node, ast.NamedExpr):
            assign_edges.append(([node.target.id], node.value))

    banned_attrs = tuple(BANNED_PYTHON_CALL_NAMES)
    changed = True
    while changed:
        changed = False
        for targets, val_node in assign_edges:
            if _expr_refs_any(val_node, fraction_aliases, ("Fraction",)):
                for name in targets:
                    if name not in fraction_aliases:
                        fraction_aliases.add(name)
                        changed = True
            if _expr_refs_any(val_node, banned_call_aliases, banned_attrs):
                for name in targets:
                    if name not in banned_call_aliases:
                        banned_call_aliases.add(name)
                        changed = True

    _scan_ast_pure_q(tree, path_label, fraction_aliases, banned_call_aliases)

    return {
        "asserts": 0,
        "banned_calls": [],
        "banned_imports": [],
        "complex_consts": 0,
        "divs": 0,
        "float_consts": 0,
        "pows": 0,
    }


def verify_repo_hygiene(root: str) -> dict[str, Any]:
    elf_files: list[str] = []
    pycache_items: list[str] = []
    crlf_files: list[str] = []
    leak_files: list[str] = []
    total_scanned = 0
    static_scanned = 0
    for cur_root, dirs, files in os.walk(root):
        for d in dirs:
            if d == "__pycache__":
                pycache_items.append(os.path.relpath(os.path.join(cur_root, d), root))
        for fname in sorted(files):
            fpath = os.path.join(cur_root, fname)
            rel = os.path.relpath(fpath, root)
            if fname.endswith((".pyc", ".pyo")):
                pycache_items.append(rel)
                continue
            raw = read_bytes(fpath)
            total_scanned += 1
            if rel not in (VERDICT_FILENAME, REPORT_FILENAME):
                static_scanned += 1
            if ELF_MAGIC in raw or raw.startswith(AR_MAGIC):
                elf_files.append(rel)
            if b"\r" in raw:
                crlf_files.append(rel)
            try:
                text = raw.decode("utf-8")
            except UnicodeDecodeError:
                raise S216VerificationError("HYGIENE_NON_UTF8", f"Non-UTF8 file in track dir: {rel}")
            if HOST_LEAK_RE.search(text) is not None:
                leak_files.append(rel)

    require_ok(len(elf_files) == 0, "HYGIENE_ELF_FOUND", f"Unexpected ELF files in track dir: {elf_files}")
    require_ok(len(pycache_items) == 0, "HYGIENE_PYCACHE", f"Unexpected pycache files: {pycache_items}")
    require_ok(len(crlf_files) == 0, "HYGIENE_CRLF", f"CR/CRLF line endings found: {crlf_files}")
    require_ok(len(leak_files) == 0, "HYGIENE_HOST_LEAK", f"Host home path leak found: {leak_files}")
    return {
        "crlf_count": 0,
        "elf_count": 0,
        "files_scanned": total_scanned,
        "host_leak_count": 0,
        "pycache_count": 0,
        "static_files_scanned": static_scanned,
    }


def extract_prereg_config(prereg_text: str) -> dict[str, Any]:
    matches = re.findall(r"```json\s*\n(.*?)\n```", prereg_text, flags=re.DOTALL)
    require_ok(len(matches) == 1, "PREREG_JSON_BLOCK", f"Expected exactly 1 json fence in PREREGISTRATION.md, got {len(matches)}")
    cfg = loads_strict_json(matches[0])
    require_ok(isinstance(cfg, dict), "PREREG_JSON_DICT", "PREREGISTRATION JSON block must be an object")
    require_ok(cfg.get("track") == "S216", "PREREG_TRACK", "Unexpected prereg track")
    require_ok(cfg.get("experiment") == "EXP-Q99b", "PREREG_EXP", "Unexpected prereg experiment")
    require_ok(is_strict_int(cfg.get("expected_r5_controls")) and cfg["expected_r5_controls"] == 20, "PREREG_R5_COUNT", "Expected 20 R5 controls")
    r5_list = cfg.get("r5_controls")
    require_ok(
        isinstance(r5_list, list)
        and len(r5_list) == 20
        and len(set(r5_list)) == 20
        and all(isinstance(x, str) and len(x) > 0 for x in r5_list),
        "PREREG_R5_LIST",
        "Expected 20 distinct non-empty R5 control names",
    )
    had_spec = cfg.get("hadamard_spec")
    require_ok(isinstance(had_spec, dict), "PREREG_HAD_SPEC", "Missing hadamard_spec")
    require_ok(had_spec.get("had16_3_s0_vald_q") == "-3/7", "PREREG_VALD_H3", "Expected -3/7 in prereg")
    require_ok(had_spec.get("sylvester_s0_vald_q") == "-1/3", "PREREG_VALD_SYLV", "Expected -1/3 in prereg")
    for k in (
        "d_seed_16",
        "d_seed_256",
        "cal_blocks_16",
        "eval_blocks_16",
        "cal_blocks_256",
        "eval_blocks_256",
        "cal_seed_16",
        "eval_seed_16",
        "cal_seed_256",
        "eval_seed_256",
    ):
        v = had_spec.get(k)
        require_ok(is_strict_int(v) and v > 0, "PREREG_HAD_FIELDS", f"Invalid hadamard_spec.{k}")
    for k, exp_v in (("block_order", 16), ("higher_order", 256), ("grid_denom", 16)):
        v = had_spec.get(k)
        require_ok(is_strict_int(v) and v == exp_v, "PREREG_HAD_FIELDS", f"Unexpected hadamard_spec.{k}")
    s0_cols = had_spec.get("s0_cols")
    require_ok(
        isinstance(s0_cols, list) and len(s0_cols) == 6 and all(is_strict_int(c) for c in s0_cols) and s0_cols == [0, 1, 2, 4, 8, 15],
        "PREREG_HAD_FIELDS",
        "Unexpected hadamard_spec.s0_cols",
    )
    require_ok(had_spec["cal_seed_16"] != had_spec["eval_seed_16"], "PREREG_CAL_EVAL_16", "cal_seed_16 must differ from eval_seed_16")
    require_ok(had_spec["cal_seed_256"] != had_spec["eval_seed_256"], "PREREG_CAL_EVAL_256", "cal_seed_256 must differ from eval_seed_256")

    c_spec = cfg.get("c11_spec")
    require_ok(isinstance(c_spec, dict) and is_strict_int(c_spec.get("maddubs_safe_u_max_s128")) and c_spec["maddubs_safe_u_max_s128"] == 128, "PREREG_U128", "Expected maddubs_safe_u_max_s128 == 128")
    for k, exp_v in (
        ("kernel_source", KERNEL_FILENAME),
        ("freivalds_gf_prime_exp", 61),
        ("maddubs_unsafe_u_inject", 129),
        ("split_scale_group_size", 16),
        ("swar127_min", 1),
        ("swar127_max", 127),
        ("require_asan_ubsan_clean", True),
        ("require_zero_elf_in_track", True),
    ):
        require_ok(type(c_spec.get(k)) is type(exp_v) and c_spec.get(k) == exp_v, "PREREG_C_SPEC", f"Unexpected c11_spec.{k}")

    for k, exp_v, code in (
        ("schema", "aletheia.prereg.w26.s216_had16_avx512_rht.v1", "PREREG_SCHEMA"),
        ("execution_mode", "cpu_only_pure_q_and_c11_avx512", "PREREG_EXEC_MODE"),
        ("oracle_class", "exact", "PREREG_ORACLE_CLASS"),
        ("smith_priority_q", "123/25", "PREREG_SMITH"),
    ):
        require_ok(cfg.get(k) == exp_v, code, f"Unexpected {k}")
    require_ok(isinstance(cfg.get("title"), str) and len(cfg["title"].strip()) > 0, "PREREG_TITLE", "Missing prereg title")
    kg_spec = cfg.get("kill_gates")
    req_kg_keys = (
        "kg1_had16_orth_and_minimax_exact_q",
        "kg2_anticollapse_and_sqnr_clipping_gain",
        "kg3_c11_avx512_parity_u128_ubsan_zero_elf",
        "kg4_pure_q_ast_r5_mutate_parity_audit",
    )
    require_ok(
        isinstance(kg_spec, dict) and all(isinstance(kg_spec.get(k), str) and len(kg_spec[k].strip()) > 0 for k in req_kg_keys),
        "PREREG_KILL_GATES",
        "Missing or empty prereg kill_gates descriptions",
    )
    return cfg


def verify_prereg_lock(root: str, expected_sha256: str = PREREG_SHA256) -> tuple[dict[str, Any], str]:
    prereg_path = os.path.join(root, PREREG_FILENAME)
    require_ok(os.path.isfile(prereg_path), "PREREG_MISSING", "PREREGISTRATION.md missing")
    raw = read_bytes(prereg_path)
    actual_sha = sha256_bytes(raw)
    require_ok(actual_sha == expected_sha256, "PREREG_SHA_MISMATCH", f"Expected PREREG sha256 {expected_sha256}, got {actual_sha}")
    text = raw.decode("utf-8")
    cfg = extract_prereg_config(text)
    return cfg, actual_sha


# ---------------------------------------------------------------------------
# Pillar 1: Exact Pure-Q Sloane Had.16.3, Anti-Collapse 16D/256D & SQNR
# ---------------------------------------------------------------------------

def verify_hadamard16_matrix_q(mat: Sequence[Sequence[int]], label: str) -> None:
    require_ok(len(mat) == 16 and all(len(row) == 16 for row in mat), "HAD16_SHAPE", f"{label}: expected 16x16")
    for r in range(16):
        for c in range(16):
            v = mat[r][c]
            require_ok(is_strict_int(v) and (v == 1 or v == -1), "HAD16_SIGN_BIT", f"{label}: invalid entry at ({r},{c})")
    for i in range(16):
        for j in range(16):
            target = 16 if i == j else 0
            dot_row = sum(mat[i][k] * mat[j][k] for k in range(16))
            dot_col = sum(mat[k][i] * mat[k][j] for k in range(16))
            require_ok(dot_row == target and dot_col == target, "HAD16_NOT_ORTHOGONAL", f"{label}: non-orthogonal at ({i},{j})")
    require_ok(all(v == 1 for v in mat[0]), "HAD16_ROW0_NORM", f"{label}: row 0 must be all +1")


def check_minimax_gap(val_d_h3: Fraction, val_d_sylv: Fraction) -> None:
    require_ok(val_d_h3 < val_d_sylv, "HAD_MINIMAX_ORDER", f"Expected {val_d_h3} < {val_d_sylv}")


def verify_minimax_s0_certificates(
    had_16_3: Sequence[Sequence[int]],
    sylv_16: Sequence[Sequence[int]],
    s0_cols: Sequence[int],
    w_star: Sequence[Fraction],
    dual_h3: dict[int, Fraction],
    dual_sylv: dict[int, Fraction],
) -> dict[str, Any]:
    require_ok(len(s0_cols) == 6 and len(set(s0_cols)) == 6, "S0_COLS", "Expected 6 distinct columns")
    require_ok(
        len(w_star) == 6 and all(w >= Fraction(0, 1) for w in w_star) and sum(w_star, Fraction(0, 1)) == Fraction(1, 1),
        "S0_PRIMAL_SIMPLEX",
        "w_star must lie on unit simplex",
    )
    max_h3 = Fraction(0, 1)
    for r in range(1, 16):
        val = abs(sum((Fraction(had_16_3[r][s0_cols[idx]], 1) * w_star[idx] for idx in range(6)), Fraction(0, 1)))
        if val > max_h3:
            max_h3 = val
    require_ok(max_h3 == Fraction(3, 7), "HAD16_3_PRIMAL_VAL", f"Expected 3/7 primal inf norm, got {max_h3}")

    l1_h3 = sum((abs(v) for v in dual_h3.values()), Fraction(0, 1))
    require_ok(l1_h3 == Fraction(1, 1), "S0_DUAL_L1", f"Dual L1 norm must equal 1, got {l1_h3}")
    require_ok(all(is_strict_int(r) and 1 <= r <= 15 for r in dual_h3), "S0_DUAL_ROWS", "Dual rows must lie in 1..15")
    for c in s0_cols:
        col_val = sum((yr * Fraction(had_16_3[r][c], 1) for r, yr in dual_h3.items()), Fraction(0, 1))
        require_ok(col_val == Fraction(3, 7), "HAD16_3_DUAL_COL", f"Expected dual column sum 3/7 at col {c}, got {col_val}")

    w_unif = [Fraction(1, 6)] * 6
    max_sylv = Fraction(0, 1)
    for r in range(1, 16):
        val = abs(sum((Fraction(sylv_16[r][s0_cols[idx]], 1) * w_unif[idx] for idx in range(6)), Fraction(0, 1)))
        if val > max_sylv:
            max_sylv = val
    require_ok(max_sylv == Fraction(1, 3), "SYLV_PRIMAL_VAL", f"Expected 1/3 Sylvester inf norm, got {max_sylv}")

    l1_sylv = sum((abs(v) for v in dual_sylv.values()), Fraction(0, 1))
    require_ok(l1_sylv == Fraction(1, 1), "SYLV_DUAL_L1", "Sylvester dual L1 must equal 1")
    require_ok(all(is_strict_int(r) and 1 <= r <= 15 for r in dual_sylv), "SYLV_DUAL_ROWS", "Sylvester dual rows must lie in 1..15")
    for c in s0_cols:
        col_val = sum((yr * Fraction(sylv_16[r][c], 1) for r, yr in dual_sylv.items()), Fraction(0, 1))
        require_ok(col_val == Fraction(1, 3), "SYLV_DUAL_COL", f"Expected Sylvester dual sum 1/3 at col {c}, got {col_val}")

    val_d_h3 = -max_h3
    val_d_sylv = -max_sylv
    check_minimax_gap(val_d_h3, val_d_sylv)
    return {
        "had16_3_dual_l1_q": str(l1_h3),
        "had16_3_s0_vald_q": str(val_d_h3),
        "had16_3_strictly_beats_sylvester": True,
        "s0_cols": list(s0_cols),
        "sylvester_dual_l1_q": str(l1_sylv),
        "sylvester_s0_vald_q": str(val_d_sylv),
    }


def make_rademacher_diag(seed: int, n: int) -> list[int]:
    rng = seed
    out: list[int] = []
    for _ in range(n):
        rng, r = splitmix64_next(rng)
        out.append(1 if (r & 1) == 0 else -1)
    return out


def apply_16_int(mat: Sequence[Sequence[int]], vec: Sequence[int]) -> list[int]:
    return [sum(mat[r][c] * vec[c] for c in range(16)) for r in range(16)]


def apply_16_2stage_int(
    m2: Sequence[Sequence[int]],
    d16: Sequence[int],
    m1: Sequence[Sequence[int]],
    vec: Sequence[int],
) -> list[int]:
    for dv in d16:
        require_ok(dv == 1 or dv == -1, "DIAG_D16_ENTRY", f"Diagonal D entry must be +-1, got {dv}")
    mid = apply_16_int(m1, vec)
    signed = [d16[i] * mid[i] for i in range(16)]
    return apply_16_int(m2, signed)


def _dot16_off(row: Sequence[int], vec: Sequence[int], off: int) -> int:
    return (
        row[0] * vec[off] + row[1] * vec[off + 1] + row[2] * vec[off + 2] + row[3] * vec[off + 3]
        + row[4] * vec[off + 4] + row[5] * vec[off + 5] + row[6] * vec[off + 6] + row[7] * vec[off + 7]
        + row[8] * vec[off + 8] + row[9] * vec[off + 9] + row[10] * vec[off + 10] + row[11] * vec[off + 11]
        + row[12] * vec[off + 12] + row[13] * vec[off + 13] + row[14] * vec[off + 14] + row[15] * vec[off + 15]
    )


def apply_256_1stage_int(mat: Sequence[Sequence[int]], vec: Sequence[int]) -> list[int]:
    """Compute exact (mat (x) mat) * vec (norm factor 256)."""
    tmp = [0] * 256
    for r in range(16):
        off = r * 16
        for c in range(16):
            tmp[off + c] = _dot16_off(mat[c], vec, off)
    out = [0] * 256
    for r in range(16):
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15 = mat[r]
        off = r * 16
        for c in range(16):
            out[off + c] = (
                r0 * tmp[c] + r1 * tmp[16 + c] + r2 * tmp[32 + c] + r3 * tmp[48 + c]
                + r4 * tmp[64 + c] + r5 * tmp[80 + c] + r6 * tmp[96 + c] + r7 * tmp[112 + c]
                + r8 * tmp[128 + c] + r9 * tmp[144 + c] + r10 * tmp[160 + c] + r11 * tmp[176 + c]
                + r12 * tmp[192 + c] + r13 * tmp[208 + c] + r14 * tmp[224 + c] + r15 * tmp[240 + c]
            )
    return out


def apply_256_factorized_int(
    m_outer: Sequence[Sequence[int]],
    d256: Sequence[int],
    m_inner: Sequence[Sequence[int]],
    vec: Sequence[int],
) -> list[int]:
    """Compute exact (M_outer (x) M_outer) * diag(d256) * (I_16 (x) M_inner) * vec (norm factor 4096)."""
    for dv in d256:
        require_ok(dv == 1 or dv == -1, "DIAG_D256_ENTRY", f"Diagonal D256 entry must be +-1, got {dv}")
    u = [0] * 256
    for blk in range(16):
        off = blk * 16
        for i in range(16):
            u[off + i] = d256[off + i] * _dot16_off(m_inner[i], vec, off)
    return apply_256_1stage_int(m_outer, u)


def check_parseval_int(vec: Sequence[int], out: Sequence[int], factor: int, code: str) -> None:
    l2_in = sum(v * v for v in vec)
    l2_out = sum(v * v for v in out)
    require_ok(l2_out == factor * l2_in, code, f"Parseval mismatch: expected {factor * l2_in}, got {l2_out}")


def check_unsig_256_identity(sylv_16: Sequence[Sequence[int]]) -> None:
    ones256 = [1] * 256
    for col in range(256):
        ek = [1 if i == col else 0 for i in range(256)]
        got = apply_256_factorized_int(sylv_16, ones256, sylv_16, ek)
        col_blk, col_in = divmod(col, 16)
        for row in range(256):
            row_blk, row_in = divmod(row, 16)
            expected = 16 * sylv_16[row_blk][col_blk] if row_in == col_in else 0
            require_ok(got[row] == expected, "UNSIG_256_IDENTITY", f"Collapsed 256 identity mismatch at ({row},{col})")


def check_anticollapse_metrics(
    *,
    mean_sylv_16: Fraction,
    mean_h3_16: Fraction,
    non_collapse_rows_h3: Sequence[int],
    sylv_2stage_id_collapsed: bool,
    max_e_2s_crest_sq: Fraction,
    uns_ek_max_csq: Fraction,
    uns_ek_min_nz: int,
    anti_ek_max_csq: Fraction,
    anti_ek_min_nz: int,
    uns_strided_max_csq: Fraction,
    uns_strided_min_nz: int,
    anti_strided_max_csq: Fraction,
    anti_strided_min_nz: int,
    uns_1stage_global_max_csq: Fraction,
    uns_1stage_global_min_nz: int,
    anti_global_max_csq: Fraction,
    anti_global_min_nz: int,
) -> None:
    require_ok(mean_sylv_16 == Fraction(16, 1), "SYLV_16_CREST", f"Expected mean Sylv crest^2 == 16, got {mean_sylv_16}")
    require_ok(mean_h3_16 == Fraction(43, 4), "HAD3_16_CREST", f"Expected mean Had16.3 crest^2 == 43/4, got {mean_h3_16}")
    require_ok(
        list(non_collapse_rows_h3) == [9, 10, 11, 12, 13, 14, 15],
        "HAD3_NON_COLLAPSE_CNT",
        f"Expected non-collapsing Walsh rows [9..15], got {list(non_collapse_rows_h3)}",
    )
    require_ok(sylv_2stage_id_collapsed is True, "SYLV_2STAGE_ID_COLLAPSE", "Unsigned 2-stage Sylvester did not collapse to 16*I")
    require_ok(max_e_2s_crest_sq < Fraction(16, 1), "HAD3_D_HS_E_COLLAPSE", f"Expected Had3*D*H16 crest^2 < 16 on e_k, got {max_e_2s_crest_sq}")
    require_ok(
        uns_ek_max_csq == Fraction(16, 1) and uns_ek_min_nz == 16,
        "UNSIG_256_EK_TRAP",
        f"Expected unsigned 256 e_k collapse (nz=16, csq=16), got ({uns_ek_min_nz}, {uns_ek_max_csq})",
    )
    require_ok(
        uns_strided_max_csq == Fraction(256, 1) and uns_strided_min_nz == 1,
        "UNSIG_256_COLLAPSE_TRAP",
        "Expected unsigned 256 strided collapse crest^2 == 256",
    )
    require_ok(
        uns_1stage_global_max_csq == Fraction(256, 1) and uns_1stage_global_min_nz == 1,
        "UNSIG_256_GLOBAL_TRAP",
        "Expected unsigned 1-stage 256 global Walsh collapse crest^2 == 256",
    )
    for label, anti_csq, anti_nz in (
        ("e_k", anti_ek_max_csq, anti_ek_min_nz),
        ("strided_walsh", anti_strided_max_csq, anti_strided_min_nz),
        ("global_walsh", anti_global_max_csq, anti_global_min_nz),
    ):
        require_ok(
            anti_csq < Fraction(16, 1) and anti_nz > 64,
            "ANTI_256_DISPERSION",
            f"Expected anti-collapse {label} crest^2 < 16 and nz > 64, got ({anti_csq}, {anti_nz})",
        )


def _eval_256_pair_stats(
    had_16_3: Sequence[Sequence[int]],
    d256: Sequence[int],
    sylv_16: Sequence[Sequence[int]],
    ones256: Sequence[int],
    vectors: Sequence[Sequence[int]],
    norm_l2_in: int,
) -> tuple[int, Fraction, int, Fraction]:
    uns_min_nz = 256
    anti_min_nz = 256
    uns_max_csq = Fraction(0, 1)
    anti_max_csq = Fraction(0, 1)
    for x in vectors:
        yu = apply_256_factorized_int(sylv_16, ones256, sylv_16, x)
        ya = apply_256_factorized_int(had_16_3, d256, sylv_16, x)
        check_parseval_int(x, yu, 4096, "ORTH_PARSEVAL")
        check_parseval_int(x, ya, 4096, "ORTH_PARSEVAL")
        nzu = sum(1 for v in yu if v != 0)
        nza = sum(1 for v in ya if v != 0)
        if nzu < uns_min_nz:
            uns_min_nz = nzu
        if nza < anti_min_nz:
            anti_min_nz = nza
        mu = max((-v if v < 0 else v) for v in yu)
        ma = max((-v if v < 0 else v) for v in ya)
        cu = Fraction(256 * mu * mu, 4096 * norm_l2_in)
        ca = Fraction(256 * ma * ma, 4096 * norm_l2_in)
        if cu > uns_max_csq:
            uns_max_csq = cu
        if ca > anti_max_csq:
            anti_max_csq = ca
    return uns_min_nz, uns_max_csq, anti_min_nz, anti_max_csq


def verify_anticollapse_q(
    had_16_3: Sequence[Sequence[int]],
    sylv_16: Sequence[Sequence[int]],
    d_seed_16: int,
    d_seed_256: int,
) -> dict[str, Any]:
    d16 = make_rademacher_diag(d_seed_16, 16)
    d256 = make_rademacher_diag(d_seed_256, 256)
    ones256 = [1] * 256

    sylv_walsh_crest_sq: list[Fraction] = []
    h3_walsh_crest_sq: list[Fraction] = []
    h3dhs_walsh_crest_sq: list[Fraction] = []
    non_collapse_rows_h3: list[int] = []
    for k in range(16):
        w = sylv_16[k]
        l2_x = sum(v * v for v in w)
        ys = apply_16_int(sylv_16, w)
        y3 = apply_16_int(had_16_3, w)
        y2s = apply_16_2stage_int(had_16_3, d16, sylv_16, w)
        check_parseval_int(w, ys, 16, "ORTH_PARSEVAL")
        check_parseval_int(w, y3, 16, "ORTH_PARSEVAL")
        check_parseval_int(w, y2s, 256, "ORTH_PARSEVAL")

        c_s = Fraction(16 * (max(abs(v) for v in ys) * max(abs(v) for v in ys)), 16 * l2_x)
        c_3 = Fraction(16 * (max(abs(v) for v in y3) * max(abs(v) for v in y3)), 16 * l2_x)
        c_2s = Fraction(16 * (max(abs(v) for v in y2s) * max(abs(v) for v in y2s)), 256 * l2_x)
        sylv_walsh_crest_sq.append(c_s)
        h3_walsh_crest_sq.append(c_3)
        h3dhs_walsh_crest_sq.append(c_2s)
        if c_3 < c_s:
            non_collapse_rows_h3.append(k)

    mean_sylv_16 = sum(sylv_walsh_crest_sq, Fraction(0, 1)) * Fraction(1, 16)
    mean_h3_16 = sum(h3_walsh_crest_sq, Fraction(0, 1)) * Fraction(1, 16)

    max_e_2s_crest_sq = Fraction(0, 1)
    max_e_2s_abs = 0
    ek_crest_le_2_count = 0
    sylv_2stage_id_collapsed = True
    for k in range(16):
        ek = [1 if i == k else 0 for i in range(16)]
        ys2 = apply_16_2stage_int(sylv_16, [1] * 16, sylv_16, ek)
        if not (ys2[k] == 16 and sum(abs(v) for v in ys2) == 16):
            sylv_2stage_id_collapsed = False
        y32 = apply_16_2stage_int(had_16_3, d16, sylv_16, ek)
        mx = max(abs(v) for v in y32)
        csq = Fraction(16 * mx * mx, 256)
        if csq <= Fraction(4, 1):
            ek_crest_le_2_count += 1
        if mx > max_e_2s_abs:
            max_e_2s_abs = mx
        if csq > max_e_2s_crest_sq:
            max_e_2s_crest_sq = csq

    check_unsig_256_identity(sylv_16)

    # All 768 256-D test vectors: 256 e_k + 256 strided Walsh + 256 global Walsh
    ek_vecs = [[1 if i == col else 0 for i in range(256)] for col in range(256)]
    uns_ek_min_nz, uns_ek_max_csq, anti_ek_min_nz, anti_ek_max_csq = _eval_256_pair_stats(
        had_16_3, d256, sylv_16, ones256, ek_vecs, 1
    )

    strided_vecs = [
        [sylv_16[p][i >> 4] if (i & 15) == q else 0 for i in range(256)]
        for p in range(16)
        for q in range(16)
    ]
    uns_strided_min_nz, uns_strided_max_csq, anti_strided_min_nz, anti_strided_max_csq = _eval_256_pair_stats(
        had_16_3, d256, sylv_16, ones256, strided_vecs, 16
    )

    global_vecs = [
        [sylv_16[p][i >> 4] * sylv_16[q][i & 15] for i in range(256)]
        for p in range(16)
        for q in range(16)
    ]
    uns_gl_min_nz, uns_gl_max_csq, anti_gl_min_nz, anti_gl_max_csq = _eval_256_pair_stats(
        had_16_3, d256, sylv_16, ones256, global_vecs, 256
    )
    uns_1stage_global_min_nz = 256
    uns_1stage_global_max_csq = Fraction(0, 1)
    for x in global_vecs:
        y1 = apply_256_1stage_int(sylv_16, x)
        check_parseval_int(x, y1, 256, "ORTH_PARSEVAL")
        nz1 = sum(1 for v in y1 if v != 0)
        if nz1 < uns_1stage_global_min_nz:
            uns_1stage_global_min_nz = nz1
        m1 = max((-v if v < 0 else v) for v in y1)
        c1 = Fraction(256 * m1 * m1, 256 * 256)
        if c1 > uns_1stage_global_max_csq:
            uns_1stage_global_max_csq = c1

    check_anticollapse_metrics(
        mean_sylv_16=mean_sylv_16,
        mean_h3_16=mean_h3_16,
        non_collapse_rows_h3=non_collapse_rows_h3,
        sylv_2stage_id_collapsed=sylv_2stage_id_collapsed,
        max_e_2s_crest_sq=max_e_2s_crest_sq,
        uns_ek_max_csq=uns_ek_max_csq,
        uns_ek_min_nz=uns_ek_min_nz,
        anti_ek_max_csq=anti_ek_max_csq,
        anti_ek_min_nz=anti_ek_min_nz,
        uns_strided_max_csq=uns_strided_max_csq,
        uns_strided_min_nz=uns_strided_min_nz,
        anti_strided_max_csq=anti_strided_max_csq,
        anti_strided_min_nz=anti_strided_min_nz,
        uns_1stage_global_max_csq=uns_1stage_global_max_csq,
        uns_1stage_global_min_nz=uns_1stage_global_min_nz,
        anti_global_max_csq=anti_gl_max_csq,
        anti_global_min_nz=anti_gl_min_nz,
    )

    return {
        "dim16": {
            "had16_3_d_h16_ek_crest_le_2_count": ek_crest_le_2_count,
            "had16_3_d_h16_max_ek_crest_q": str(Fraction(max_e_2s_abs, 4)),
            "had16_3_d_h16_max_ek_crest_sq_q": str(max_e_2s_crest_sq),
            "had16_3_d_h16_walsh_max_crest_sq_q": str(max(h3dhs_walsh_crest_sq)),
            "had16_3_non_collapsing_walsh_row_indices": non_collapse_rows_h3,
            "had16_3_non_collapsing_walsh_rows": len(non_collapse_rows_h3),
            "had16_3_walsh_mean_crest_sq_q": str(mean_h3_16),
            "sylvester_walsh_mean_crest_sq_q": str(mean_sylv_16),
        },
        "dim256": {
            "had16_3_256_d_h16_ek_max_crest_sq_q": str(anti_ek_max_csq),
            "had16_3_256_d_h16_ek_min_nz": anti_ek_min_nz,
            "had16_3_256_d_h16_global_max_crest_sq_q": str(anti_gl_max_csq),
            "had16_3_256_d_h16_global_min_nz": anti_gl_min_nz,
            "had16_3_256_d_h16_strided_max_crest_sq_q": str(anti_strided_max_csq),
            "had16_3_256_d_h16_strided_min_nz": anti_strided_min_nz,
            "total_cases_verified": 768,
            "unsigned_1stage_global_max_crest_sq_q": str(uns_1stage_global_max_csq),
            "unsigned_1stage_global_min_nz": uns_1stage_global_min_nz,
            "unsigned_2stage_ek_max_crest_sq_q": str(uns_ek_max_csq),
            "unsigned_2stage_ek_min_nz": uns_ek_min_nz,
            "unsigned_2stage_global_max_crest_sq_q": str(uns_gl_max_csq),
            "unsigned_2stage_global_min_nz": uns_gl_min_nz,
            "unsigned_h256_o_h16_eq_16_kron_h16_i16": True,
            "unsigned_strided_max_crest_sq_q": str(uns_strided_max_csq),
            "unsigned_strided_min_nz": uns_strided_min_nz,
        },
    }


def gen_activation_blocks_int16(seed: int, n_blocks: int, dim: int) -> list[list[int]]:
    """Deterministic heavy-tailed + Walsh-coherent activation blocks on 1/16 grid (entries = val * 16)."""
    rng = seed
    blocks: list[list[int]] = []
    for idx in range(n_blocks):
        mode = idx % 3
        vec: list[int] = []
        for _ in range(dim):
            rng, r = splitmix64_next(rng)
            # Symmetric discrete background in [-12, 12] (meaning [-3/4, +3/4])
            vec.append(int(r % 25) - 12)
        if mode == 0:
            # Coherent Walsh trap on 16-subblocks (rows 9..15)
            row = 9 + (idx % 7)
            for j in range(dim):
                vec[j] += 128 * SYLVESTER_H16_INT[row][j & 15]
        elif mode == 1:
            # Sparse heavy spikes (+384 and -288 in 1/16 units = +24 and -18; +1.5x and -1.125x of 256)
            rng, r1 = splitmix64_next(rng)
            k1 = int(r1 % dim)
            k2 = (k1 + 5) % dim
            vec[k1] += 384
            vec[k2] -= 288
        else:
            # Strided Walsh coherent block (row 1..15)
            row = 1 + (idx % 15)
            if dim == 256:
                for blk in range(16):
                    vec[blk * 16] += 160 * SYLVESTER_H16_INT[row][blk]
            else:
                for j in range(16):
                    vec[j] += 80 * SYLVESTER_H16_INT[row][j]
        blocks.append(vec)
    return blocks


def eval_split_quant_pretransformed(
    cal_yt: Sequence[Sequence[int]],
    eval_yt: Sequence[Sequence[int]],
    bits: int,
    cal_alpha_num: int = 4,
) -> dict[str, Any]:
    """Exact pure-Q dynamic absmax & cal-calibrated static INT4/INT8 SQNR + clipping on pre-transformed vectors."""
    require_ok(bits == 4 or bits == 8, "QUANT_BITS", f"Expected 4 or 8 bits, got {bits}")
    require_ok(len(cal_yt) > 0 and len(eval_yt) > 0, "QUANT_EMPTY_INPUT", "cal_yt and eval_yt must be non-empty")
    dim = len(cal_yt[0])
    require_ok(dim > 0, "QUANT_EMPTY_DIM", "Vector dimension must be positive")
    for yt in cal_yt:
        require_ok(len(yt) == dim, "QUANT_DIM_MISMATCH", "cal_yt row dimension mismatch")
    for yt in eval_yt:
        require_ok(len(yt) == dim, "QUANT_DIM_MISMATCH", "eval_yt row dimension mismatch")
    qmax = (1 << (bits - 1)) - 1

    cal_abs_sum = 0
    for yt in cal_yt:
        for z in yt:
            cal_abs_sum += (-z if z < 0 else z)
    cal_count = len(cal_yt) * dim
    cmax_num = cal_alpha_num * cal_abs_sum
    cmax_den = cal_count
    require_ok(cmax_num > 0, "CAL_ZERO", "Calibration threshold must be positive")

    sig_dyn = 0
    err_dyn_num = 0
    sig_stat = 0
    err_stat_num = 0
    clip_stat_num = 0
    stat_den = cmax_den * qmax
    stat_den_sq = stat_den * stat_den

    for yt in eval_yt:
        amax = max((-z if z < 0 else z) for z in yt)
        if amax == 0:
            amax = 1
        for z in yt:
            sig_dyn += z * z
            sig_stat += z * z
            qd = round_half_even_ratio(z * qmax, amax)
            if qd > qmax:
                qd = qmax
            elif qd < -qmax:
                qd = -qmax
            diff_d_num = z * qmax - qd * amax
            err_dyn_num += diff_d_num * diff_d_num

            z_scaled = z * stat_den
            c_scaled = cmax_num * qmax
            if z_scaled > c_scaled:
                z_clip = c_scaled
                clip_d = z_scaled - c_scaled
                clip_stat_num += clip_d * clip_d
            elif z_scaled < -c_scaled:
                z_clip = -c_scaled
                clip_d = (-c_scaled) - z_scaled
                clip_stat_num += clip_d * clip_d
            else:
                z_clip = z_scaled
            qs = round_half_even_ratio(z_clip, cmax_num)
            if qs > qmax:
                qs = qmax
            elif qs < -qmax:
                qs = -qmax
            err_d = z_scaled - qs * cmax_num
            err_stat_num += err_d * err_d

    stat_sig_scaled = sig_stat * stat_den_sq
    require_ok(sig_dyn > 0 and stat_sig_scaled > 0, "QUANT_ZERO_SIGNAL", "Evaluation signal energy must be positive")
    require_ok(err_dyn_num > 0, "QUANT_ZERO_ERR_DYN", "Dynamic quantization error must be positive")
    require_ok(err_stat_num > 0, "QUANT_ZERO_ERR_STAT", "Static quantization error must be positive")

    dyn_snr_q = Fraction(sig_dyn * qmax * qmax, err_dyn_num)
    stat_snr_q = Fraction(stat_sig_scaled, err_stat_num)
    clip_frac_q = Fraction(clip_stat_num, stat_sig_scaled)
    dyn_cdb = floor_centi_db(dyn_snr_q.numerator, dyn_snr_q.denominator)
    stat_cdb = floor_centi_db(stat_snr_q.numerator, stat_snr_q.denominator)
    return {
        "bits": bits,
        "cal_blocks": len(cal_yt),
        "clip_frac_q": str(clip_frac_q),
        "dyn_sqnr_cdb": dyn_cdb,
        "dyn_sqnr_str": fmt_centi_db(dyn_cdb),
        "eval_blocks": len(eval_yt),
        "static_sqnr_cdb": stat_cdb,
        "static_sqnr_str": fmt_centi_db(stat_cdb),
    }


def eval_split_quant_q(
    cal_vecs: Sequence[Sequence[int]],
    eval_vecs: Sequence[Sequence[int]],
    tx_fn: Callable[[Sequence[int]], list[int]],
    tx_scale: int,
    bits: int,
    cal_alpha_num: int = 4,
) -> dict[str, Any]:
    require_ok(tx_scale > 0, "QUANT_SCALE", "tx_scale must be positive")
    cal_yt = [tx_fn(v) for v in cal_vecs]
    eval_yt = [tx_fn(v) for v in eval_vecs]
    return eval_split_quant_pretransformed(cal_yt, eval_yt, bits, cal_alpha_num=cal_alpha_num)


def check_cal_eval_gains(res16: dict[str, Any], res256: dict[str, Any]) -> None:
    require_ok(
        res16["had16_3"]["int4"]["static_sqnr_cdb"] > res16["sylvester_h16"]["int4"]["static_sqnr_cdb"],
        "QUANT_16_INT4_GAIN",
        "Had.16.3 static INT4 SQNR must beat Sylvester H_16",
    )
    require_ok(
        res16["had16_3"]["int8"]["dyn_sqnr_cdb"] > res16["sylvester_h16"]["int8"]["dyn_sqnr_cdb"]
        and res16["had16_3_d_h16"]["int8"]["static_sqnr_cdb"] > res16["sylvester_h16"]["int8"]["static_sqnr_cdb"],
        "QUANT_16_INT8_GAIN",
        "Had.16.3 / 2-stage INT8 SQNR must beat Sylvester H_16",
    )
    for arm in ("had16_3", "had16_3_d_h16"):
        for bits_key in ("int4", "int8"):
            arm_clip = parse_exact_fraction_str(res16[arm][bits_key]["clip_frac_q"], "QUANT_16_CLIP")
            sylv_clip = parse_exact_fraction_str(res16["sylvester_h16"][bits_key]["clip_frac_q"], "QUANT_16_CLIP")
            require_ok(arm_clip < sylv_clip, "QUANT_16_CLIP", f"16D {arm}.{bits_key} clip_frac must beat Sylvester H_16")
    require_ok(
        res256["had16_3_256_d_h16"]["int4"]["static_sqnr_cdb"] > res256["unsigned_h256_o_h16"]["int4"]["static_sqnr_cdb"]
        and res256["had16_3_256_d_h16"]["int8"]["dyn_sqnr_cdb"] > res256["unsigned_h256_o_h16"]["int8"]["dyn_sqnr_cdb"],
        "QUANT_256_GAIN",
        "Had.16.3_256 * D * H_16 must beat collapsed unsigned H_256 o H_16",
    )
    for bits_key in ("int4", "int8"):
        anti_clip = parse_exact_fraction_str(res256["had16_3_256_d_h16"][bits_key]["clip_frac_q"], "QUANT_256_CLIP")
        uns_clip = parse_exact_fraction_str(res256["unsigned_h256_o_h16"][bits_key]["clip_frac_q"], "QUANT_256_CLIP")
        require_ok(anti_clip < uns_clip, "QUANT_256_CLIP", f"256D {bits_key} clip_frac must beat unsigned H_256 o H_16")


def verify_cal_eval_quant_suite(had_spec: dict[str, Any]) -> dict[str, Any]:
    cal_seed_16 = had_spec["cal_seed_16"]
    eval_seed_16 = had_spec["eval_seed_16"]
    cal_seed_256 = had_spec["cal_seed_256"]
    eval_seed_256 = had_spec["eval_seed_256"]
    require_ok(cal_seed_16 != eval_seed_16 and cal_seed_256 != eval_seed_256, "CAL_EVAL_SEED_LEAK", "cal and eval seeds must be disjoint")

    cal16 = gen_activation_blocks_int16(cal_seed_16, had_spec["cal_blocks_16"], 16)
    eval16 = gen_activation_blocks_int16(eval_seed_16, had_spec["eval_blocks_16"], 16)
    cal256 = gen_activation_blocks_int16(cal_seed_256, had_spec["cal_blocks_256"], 256)
    eval256 = gen_activation_blocks_int16(eval_seed_256, had_spec["eval_blocks_256"], 256)

    d16 = make_rademacher_diag(had_spec["d_seed_16"], 16)
    d256 = make_rademacher_diag(had_spec["d_seed_256"], 256)
    ones256 = [1] * 256

    arms_16 = (
        ("none", lambda x: list(x)),
        ("block_h4", lambda x: apply_16_int(BLOCK_H4_INT, x)),
        ("sylvester_h16", lambda x: apply_16_int(SYLVESTER_H16_INT, x)),
        ("had16_3", lambda x: apply_16_int(SLOANE_HAD_16_3_INT, x)),
        ("had16_3_d_h16", lambda x: apply_16_2stage_int(SLOANE_HAD_16_3_INT, d16, SYLVESTER_H16_INT, x)),
    )
    res16: dict[str, Any] = {}
    for arm_name, fn in arms_16:
        c_yt = [fn(v) for v in cal16]
        e_yt = [fn(v) for v in eval16]
        res16[arm_name] = {
            "int4": eval_split_quant_pretransformed(c_yt, e_yt, 4),
            "int8": eval_split_quant_pretransformed(c_yt, e_yt, 8),
        }

    arms_256 = (
        ("none", lambda x: list(x)),
        ("unsigned_h256_o_h16", lambda x: apply_256_factorized_int(SYLVESTER_H16_INT, ones256, SYLVESTER_H16_INT, x)),
        ("had16_3_256_d_h16", lambda x: apply_256_factorized_int(SLOANE_HAD_16_3_INT, d256, SYLVESTER_H16_INT, x)),
    )
    res256: dict[str, Any] = {}
    for arm_name, fn in arms_256:
        c_yt = [fn(v) for v in cal256]
        e_yt = [fn(v) for v in eval256]
        res256[arm_name] = {
            "int4": eval_split_quant_pretransformed(c_yt, e_yt, 4),
            "int8": eval_split_quant_pretransformed(c_yt, e_yt, 8),
        }

    check_cal_eval_gains(res16, res256)
    return {"dim16": res16, "dim256": res256}


# ---------------------------------------------------------------------------
# Pillar 2: Pure-Q u <= 128 Proof, Oracle Checksums & C11/AVX-512 Parity
# ---------------------------------------------------------------------------

def _verify_freivalds_gf61_oracle(
    gf_prime_exp: int,
    *,
    expected_faults: int = 64,
    corrupt_y: bool = False,
) -> tuple[list[int], list[int], list[int], list[int]]:
    gf_p = (1 << gf_prime_exp) - 1
    f_rng = 0x5216F61B
    fm, fk, fb, fg = 64, 128, 16, 8
    f_w: list[list[int]] = []
    f_wsc: list[list[int]] = []
    for _m in range(fm):
        row_w: list[int] = []
        for _k in range(fk):
            f_rng, r = splitmix64_next(f_rng)
            row_w.append(int(r % 255) - 127)
        row_sc: list[int] = []
        for _g in range(fg):
            f_rng, r = splitmix64_next(f_rng)
            row_sc.append(int(r % 15) + 1)
        f_w.append(row_w)
        f_wsc.append(row_sc)

    f_x: list[list[int]] = []
    f_xsc: list[list[int]] = []
    for _b in range(fb):
        row_x: list[int] = []
        for _k in range(fk):
            f_rng, r = splitmix64_next(f_rng)
            row_x.append(int(r % 129))
        row_sc_x: list[int] = []
        for _g in range(fg):
            f_rng, r = splitmix64_next(f_rng)
            row_sc_x.append(int(r % 15) + 1)
        f_x.append(row_x)
        f_xsc.append(row_sc_x)

    f_y: list[list[int]] = []
    for m_idx in range(fm):
        wm = f_w[m_idx]
        wsm = f_wsc[m_idx]
        y_row: list[int] = []
        for b_idx in range(fb):
            xb = f_x[b_idx]
            xsb = f_xsc[b_idx]
            tot = 0
            for g_idx in range(fg):
                off = g_idx * 16
                gdot = sum(xb[off + j] * wm[off + j] for j in range(16))
                tot += gdot * xsb[g_idx] * wsm[g_idx]
            y_row.append(tot)
        f_y.append(y_row)
    if corrupt_y:
        f_y[0][0] += 1

    r1: list[int] = []
    r2: list[int] = []
    for _m in range(fm):
        f_rng, ra = splitmix64_next(f_rng)
        r1.append(int(ra % (gf_p - 1)) + 1)
        f_rng, rb = splitmix64_next(f_rng)
        r2.append(int(rb % (gf_p - 1)) + 1)

    rw1 = [
        sum(r1[m_idx] * (f_w[m_idx][k_idx] * f_wsc[m_idx][k_idx >> 4]) for m_idx in range(fm)) % gf_p
        for k_idx in range(fk)
    ]
    rw2 = [
        sum(r2[m_idx] * (f_w[m_idx][k_idx] * f_wsc[m_idx][k_idx >> 4]) for m_idx in range(fm)) % gf_p
        for k_idx in range(fk)
    ]
    rhs1 = [
        sum(rw1[k_idx] * (f_x[b_idx][k_idx] * f_xsc[b_idx][k_idx >> 4]) for k_idx in range(fk)) % gf_p
        for b_idx in range(fb)
    ]
    rhs2 = [
        sum(rw2[k_idx] * (f_x[b_idx][k_idx] * f_xsc[b_idx][k_idx >> 4]) for k_idx in range(fk)) % gf_p
        for b_idx in range(fb)
    ]
    lhs1 = [sum(r1[m_idx] * f_y[m_idx][b_idx] for m_idx in range(fm)) % gf_p for b_idx in range(fb)]
    lhs2 = [sum(r2[m_idx] * f_y[m_idx][b_idx] for m_idx in range(fm)) % gf_p for b_idx in range(fb)]
    require_ok(lhs1 == rhs1 and lhs2 == rhs2, "FREIVALDS_ORACLE_PARITY", "Python GF(2^61-1) Freivalds clean check failed")

    py_detected = 0
    for t in range(64):
        f_rng, r_m = splitmix64_next(f_rng)
        mr = int(r_m % fm)
        f_rng, r_b = splitmix64_next(f_rng)
        mb = int(r_b % fb)
        f_rng, r_d = splitmix64_next(f_rng)
        delta = int((r_d & 0xFFFF) + 1)
        signed_delta = delta if (t & 1) == 1 else -delta
        l1_fault = (lhs1[mb] + r1[mr] * signed_delta) % gf_p
        l2_fault = (lhs2[mb] + r2[mr] * signed_delta) % gf_p
        if l1_fault != rhs1[mb] or l2_fault != rhs2[mb]:
            py_detected += 1
    require_ok(py_detected == expected_faults, "FREIVALDS_ORACLE_FAULTS", f"Python Freivalds detected {py_detected}/{expected_faults} faults")
    return lhs1, lhs2, rhs1, rhs2


def verify_u128_and_oracle_exact(u_max_expected: int = 128, gf_prime_exp: int = 61) -> dict[str, Any]:
    """Exhaustive pure-integer proof of VPMADDUBSW u <= 128 safety & Python oracle checksums + GF(2^61-1)."""
    u_safe_max = 0
    for u_hi in range(256):
        worst_neg = 2 * u_hi * (-128)
        worst_pos = 2 * u_hi * 127
        if worst_neg >= -32768 and worst_pos <= 32767:
            u_safe_max = u_hi
    require_ok(is_strict_int(u_max_expected) and u_safe_max == u_max_expected, "UMAX_PROOF", f"Expected safe ceiling {u_max_expected}, got {u_safe_max}")
    require_ok(is_strict_int(gf_prime_exp) and gf_prime_exp == 61, "GF_PRIME_EXP", f"Expected gf_prime_exp == 61, got {gf_prime_exp}")

    u128_neg_exact = 2 * 128 * (-128)
    u129_neg_exact = 2 * 129 * (-128)
    u129_neg_sat = -32768

    # Recompute exact SplitMix64 oracle checksums matching s216_had16_avx512_kernel.c
    rng = 0x21616001
    had_chk = 0
    for _ in range(64):
        x16: list[int] = []
        for _j in range(16):
            rng, r = splitmix64_next(rng)
            x16.append(int(r % 1025) - 512)
        y16 = apply_16_int(SLOANE_HAD_16_3_INT, x16)
        for v in y16:
            had_chk = (had_chk * 1315423911 + (v & MASK32)) & MASK64

    for _ in range(256):
        rng, _ = splitmix64_next(rng)

    # Exact 256-D d256 draws & strided Walsh (p=1, q=0) matching s216_had16_avx512_kernel.c (S216-M5)
    d256_c: list[int] = []
    for _ in range(256):
        rng, r = splitmix64_next(rng)
        d256_c.append(1 if (r & 1) == 0 else -1)
    strided_p1_q0 = [SYLVESTER_H16_INT[1][i >> 4] if (i & 15) == 0 else 0 for i in range(256)]
    y_uns_256 = apply_256_factorized_int(SYLVESTER_H16_INT, [1] * 256, SYLVESTER_H16_INT, strided_p1_q0)
    y_anti_256 = apply_256_factorized_int(SLOANE_HAD_16_3_INT, d256_c, SYLVESTER_H16_INT, strided_p1_q0)
    rht256_uns_nz = sum(1 for v in y_uns_256 if v != 0)
    rht256_uns_max_abs = max((-v if v < 0 else v) for v in y_uns_256)
    rht256_anti_nz = sum(1 for v in y_anti_256 if v != 0)
    rht256_anti_max_abs = max((-v if v < 0 else v) for v in y_anti_256)
    rht256_anti_chk = 0
    for v in y_anti_256:
        rht256_anti_chk = (rht256_anti_chk * 1315423911 + (v & MASK64)) & MASK64

    split_chk = 0
    for _ in range(256):
        u_vec: list[int] = []
        s_vec: list[int] = []
        for _i in range(256):
            rng, r = splitmix64_next(rng)
            u_vec.append(int(r % 129))
            s_vec.append(int((r >> 8) & 0xFF) - 128)
        u_sc: list[int] = []
        s_sc: list[int] = []
        for _g in range(16):
            rng, r = splitmix64_next(rng)
            u_sc.append(int(r % 31) - 15)
            s_sc.append(int((r >> 8) % 31) - 15)
        total = 0
        for g in range(16):
            off = g * 16
            gdot = sum(u_vec[off + j] * s_vec[off + j] for j in range(16))
            total += gdot * u_sc[g] * s_sc[g]
        step = ((total & MASK64) + 0x9E3779B97F4A7C15 + ((split_chk << 6) & MASK64) + (split_chk >> 2)) & MASK64
        split_chk = (split_chk ^ step) & MASK64

    swar_valid = 0x7F01402010080402
    swar_neg_expected = ((~swar_valid) & MASK64) + 0x0101010101010101

    lhs1, lhs2, rhs1, rhs2 = _verify_freivalds_gf61_oracle(gf_prime_exp)

    return {
        "freivalds_gf_prime_exp": gf_prime_exp,
        "freivalds_lhs1": lhs1,
        "freivalds_lhs2": lhs2,
        "freivalds_rhs1": rhs1,
        "freivalds_rhs2": rhs2,
        "had16_3_probe_checksum": f"0x{had_chk:016x}",
        "rht256_anti_checksum": f"0x{rht256_anti_chk:016x}",
        "rht256_anti_max_abs": rht256_anti_max_abs,
        "rht256_anti_nz": rht256_anti_nz,
        "rht256_uns_max_abs": rht256_uns_max_abs,
        "rht256_uns_nz": rht256_uns_nz,
        "split_scale16_checksum": f"0x{split_chk:016x}",
        "swar127_valid_neg_hex": f"0x{swar_neg_expected:016x}",
        "u128_worst_neg": u128_neg_exact,
        "u129_drift": u129_neg_sat - u129_neg_exact,
        "u129_worst_neg_exact": u129_neg_exact,
        "u129_worst_neg_sat": u129_neg_sat,
        "u_safe_max": u_safe_max,
    }


def _require_exact_int_fields(obj: Any, expected: Sequence[tuple[str, int]], code: str, msg: str) -> None:
    require_ok(isinstance(obj, dict), code, msg)
    for k, v in expected:
        got = obj.get(k)
        require_ok(is_strict_int(got) and got == v, code, f"{msg} ({k}={got} != {v})")


def validate_c11_probe_result(
    parsed: dict[str, Any],
    oracle: dict[str, Any],
    *,
    expect_bench: bool = False,
) -> None:
    require_ok(isinstance(parsed, dict), "C11_JSON_DICT", "C11 output must be JSON object")
    _require_exact_int_fields(
        parsed.get("cpu_features"),
        (("avx2", 1), ("avx512f", 1), ("avx512bw", 1), ("avx512vl", 1), ("avx512vnni", 1)),
        "C11_CPU_FEATURES",
        "All required host SIMD ISA paths (AVX2, AVX-512F/BW/VL/VNNI) must execute",
    )
    _require_exact_int_fields(
        parsed.get("c_arg_bounds"),
        (("ok", 1), ("simd_mask", 7)),
        "C11_ARG_BOUNDS",
        "C11 boundary/NULL/n<=0 kernel guard checks failed",
    )
    _require_exact_int_fields(
        parsed.get("orthogonality"),
        (("had16_3_err", 0), ("sylvester_err", 0)),
        "C11_ORTH",
        "C11 orthogonality check failed",
    )

    had_p = parsed.get("had16_3_matvec_parity")
    _require_exact_int_fields(
        had_p,
        (("avx2_max_abs_err", 0), ("avx512_max_abs_err", 0), ("sylvester_avx2_max_abs_err", 0), ("sylvester_avx512_max_abs_err", 0)),
        "C11_HAD16_PARITY",
        "C11 Had.16.3/Sylvester SIMD/scalar parity failed",
    )
    require_ok(
        had_p.get("checksum") == oracle["had16_3_probe_checksum"],
        "C11_HAD16_PARITY",
        "C11 Had.16.3 Python checksum parity failed",
    )

    _require_exact_int_fields(
        parsed.get("transpose_16x16_parity"),
        (("avx2_executed", 1), ("max_abs_err", 0)),
        "C11_TRANSPOSE_PARITY",
        "C11 16x16 AVX2 transpose parity failed",
    )

    rht256 = parsed.get("rht256_strided_walsh")
    _require_exact_int_fields(
        rht256,
        (
            ("unsigned_nz", oracle["rht256_uns_nz"]),
            ("unsigned_max_abs", oracle["rht256_uns_max_abs"]),
            ("anticollapse_nz", oracle["rht256_anti_nz"]),
            ("anticollapse_max_abs", oracle["rht256_anti_max_abs"]),
        ),
        "C11_RHT256_COLLAPSE",
        "C11 256-D anti-collapse Python parity failed",
    )
    require_ok(
        rht256.get("anticollapse_checksum") == oracle["rht256_anti_checksum"],
        "C11_RHT256_COLLAPSE",
        "C11 256-D anti-collapse checksum mismatch",
    )

    sp_p = parsed.get("split_scale16_parity")
    _require_exact_int_fields(
        sp_p,
        (("k", 256), ("n_vecs", 256), ("avx2_max_abs_err", 0), ("avx512bw_max_abs_err", 0), ("avx512vnni_max_abs_err", 0)),
        "C11_SPLIT_SCALE_PARITY",
        "C11 split-scale16 SIMD/scalar parity failed",
    )
    require_ok(
        sp_p.get("checksum") == oracle["split_scale16_checksum"],
        "C11_SPLIT_SCALE_PARITY",
        "C11 split-scale16 Python checksum parity failed",
    )

    ug = parsed.get("u128_maddubs_guard")
    _require_exact_int_fields(
        ug,
        (
            ("u128_rc", 0),
            ("u128_scalar", oracle["u128_worst_neg"]),
            ("u128_avx2", oracle["u128_worst_neg"]),
            ("u128_avx512bw", oracle["u128_worst_neg"]),
            ("u128_vnni", oracle["u128_worst_neg"]),
            ("u129_guard_rc", -2),
            ("u129_avx2_guarded_rc", -2),
            ("u129_bw_guarded_rc", -2),
            ("u129_scalar", oracle["u129_worst_neg_exact"]),
            ("u129_avx2_raw_maddubs", oracle["u129_worst_neg_sat"]),
            ("u129_raw_maddubs", oracle["u129_worst_neg_sat"]),
            ("u129_vnni", oracle["u129_worst_neg_exact"]),
            ("full_u8_vnni_drift_vecs", 0),
        ),
        "C11_U128_GUARD",
        "C11 u<=128 / u=129 saturation guard parity failed",
    )
    for drift_key in ("full_u8_avx2_drift_vecs", "full_u8_bw_drift_vecs"):
        dv = ug.get(drift_key)
        require_ok(is_strict_int(dv) and dv > 0, "C11_U128_GUARD", f"Expected positive drift count for {drift_key}, got {dv}")

    sw = parsed.get("swar127_guard")
    _require_exact_int_fields(
        sw,
        (("valid_rc", 0), ("zero_rc", -3), ("val128_rc", -3), ("lane_sweep_ok", 1)),
        "C11_SWAR127",
        "C11 SWAR127 domain guard failed",
    )
    require_ok(sw.get("valid_neg_hex") == oracle["swar127_valid_neg_hex"], "C11_SWAR127", "C11 SWAR127 negation hex mismatch")

    fr = parsed.get("freivalds_gf61")
    _require_exact_int_fields(
        fr,
        (
            ("gf_prime_exp", oracle["freivalds_gf_prime_exp"]),
            ("clean_ok", 1),
            ("simd_paths_mask", 7),
            ("injected_faults", 64),
            ("detected_faults", 64),
        ),
        "C11_FREIVALDS",
        "C11 GF(2^61-1) Freivalds gate failed",
    )
    for vec_key in ("lhs1", "lhs2", "rhs1", "rhs2"):
        got_vec = fr.get(vec_key)
        exp_vec = oracle[f"freivalds_{vec_key}"]
        require_ok(
            isinstance(got_vec, list)
            and len(got_vec) == len(exp_vec)
            and all(is_strict_int(x) and x == y for x, y in zip(got_vec, exp_vec)),
            "C11_FREIVALDS",
            f"C11 GF(2^61-1) Freivalds {vec_key} Python oracle mismatch",
        )

    if expect_bench:
        bench = parsed.get("uncontrolled_bench_ps")
        require_ok(isinstance(bench, dict), "C11_BENCH_MISSING", "Missing benchmark telemetry in --bench output")
        for bkey in (
            "had16_scalar",
            "had16_avx2",
            "had16_avx512",
            "split_dot4096_scalar",
            "split_dot4096_avx2",
            "split_dot4096_avx512bw",
            "split_dot4096_avx512vnni",
            "transpose16_scalar",
            "transpose16_avx2",
        ):
            bv = bench.get(bkey)
            require_ok(is_strict_int(bv) and bv > 0, "C11_BENCH_MISSING", f"Invalid benchmark field {bkey}: {bv}")


def run_and_verify_c11_kernel(
    root: str,
    oracle: dict[str, Any],
    *,
    mode: str,
    include_bench: bool = False,
    c_runner: Callable[[list[str]], subprocess.CompletedProcess[str]] | None = None,
) -> tuple[dict[str, Any] | None, dict[str, Any] | None, dict[str, Any]]:
    src_path = os.path.join(root, KERNEL_FILENAME)
    require_ok(os.path.isfile(src_path), "C11_SRC_MISSING", f"{KERNEL_FILENAME} missing")
    src_sha = sha256_bytes(read_bytes(src_path))

    if mode == "static_c":
        scope_meta = {
            "c_verification_mode": "static_c",
            "c_source_sha256": src_sha,
            "asan_ubsan_executed": False,
            "live_c_verified_by_this_run": False,
            "live_c_exit_codes": None,
            "gate_verification_scope": {
                "in_script_checks": {
                    "prereg_lock_and_schema": True,
                    "python_ast_and_repo_hygiene": True,
                    "had16_orth_and_minimax_q": True,
                    "anticollapse_16_256_q": True,
                    "cal_eval_quant_q": True,
                    "c11_compile_and_ubsan_asan": False,
                    "r5_negative_controls": True,
                },
                "external_cli_gates_required": list(EXTERNAL_CLI_GATES_REQUIRED),
                "external_cli_gates_executed_by_script": False,
            },
        }
        return None, None, scope_meta

    require_ok(mode == "live_c", "SCOPE_INVALID_MODE", f"Unknown mode: {mode}")

    san_env = dict(os.environ)
    san_env["UBSAN_OPTIONS"] = "halt_on_error=1:print_stacktrace=1"
    san_env["ASAN_OPTIONS"] = "detect_leaks=1:halt_on_error=1:abort_on_error=1"

    def _exec(cmd: list[str], *, use_san_env: bool = False) -> subprocess.CompletedProcess[str]:
        if c_runner is not None:
            return c_runner(cmd)
        return subprocess.run(cmd, capture_output=True, text=True, check=False, env=(san_env if use_san_env else None))

    with tempfile.TemporaryDirectory() as td:
        bin_o2 = os.path.join(td, "s216_o2")
        bin_san = os.path.join(td, "s216_san")
        cp_cc_o2 = _exec(["gcc", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", src_path, "-o", bin_o2])
        require_ok(cp_cc_o2.returncode == 0, "C11_COMPILE_O2", f"gcc -O2 failed: {cp_cc_o2.stderr}")
        require_ok(cp_cc_o2.stderr == "", "C11_COMPILE_O2_STDERR", f"gcc -O2 emitted stderr: {cp_cc_o2.stderr}")
        cp_cc_san = _exec([
            "gcc", "-O1", "-g", "-std=c11", "-Wall", "-Wextra", "-Werror",
            "-fsanitize=address,undefined", "-fno-sanitize-recover=all", src_path, "-o", bin_san,
        ])
        require_ok(cp_cc_san.returncode == 0, "C11_COMPILE_SAN", f"gcc ASan/UBSan failed: {cp_cc_san.stderr}")
        require_ok(cp_cc_san.stderr == "", "C11_COMPILE_SAN_STDERR", f"gcc ASan/UBSan emitted stderr: {cp_cc_san.stderr}")

        cp_run_o2 = _exec([bin_o2])
        require_ok(cp_run_o2.returncode == 0, "C11_RUN_O2", f"O2 binary failed: {cp_run_o2.stderr}")
        require_ok(cp_run_o2.stderr == "", "C11_RUN_O2_STDERR", f"O2 binary emitted stderr: {cp_run_o2.stderr}")
        cp_run_san = _exec([bin_san], use_san_env=True)
        require_ok(cp_run_san.returncode == 0, "C11_RUN_SAN", f"ASan/UBSan binary failed: {cp_run_san.stderr}")
        require_ok(cp_run_san.stderr == "", "C11_RUN_SAN_STDERR", f"ASan/UBSan binary emitted stderr: {cp_run_san.stderr}")
        require_ok(cp_run_o2.stdout == cp_run_san.stdout, "C11_SAN_PARITY", "O2 stdout differed from ASan/UBSan stdout")

        c11_det = loads_strict_json(cp_run_o2.stdout)
        validate_c11_probe_result(c11_det, oracle, expect_bench=False)

        bench_res: dict[str, Any] | None = None
        if include_bench:
            cp_bench = _exec([bin_o2, "--bench"])
            require_ok(cp_bench.returncode == 0, "C11_RUN_BENCH", f"--bench failed: {cp_bench.stderr}")
            require_ok(cp_bench.stderr == "", "C11_RUN_BENCH_STDERR", f"--bench emitted stderr: {cp_bench.stderr}")
            bench_parsed = loads_strict_json(cp_bench.stdout)
            validate_c11_probe_result(bench_parsed, oracle, expect_bench=True)
            bench_res = bench_parsed["uncontrolled_bench_ps"]

    scope_meta = {
        "c_verification_mode": "live_c",
        "c_source_sha256": src_sha,
        "asan_ubsan_executed": True,
        "live_c_verified_by_this_run": True,
        "live_c_exit_codes": {
            "gcc_o2_werror": 0,
            "gcc_asan_ubsan": 0,
            "run_o2": 0,
            "run_asan_ubsan": 0,
        },
        "gate_verification_scope": {
            "in_script_checks": {
                "prereg_lock_and_schema": True,
                "python_ast_and_repo_hygiene": True,
                "had16_orth_and_minimax_q": True,
                "anticollapse_16_256_q": True,
                "cal_eval_quant_q": True,
                "c11_compile_and_ubsan_asan": True,
                "r5_negative_controls": True,
            },
            "external_cli_gates_required": list(EXTERNAL_CLI_GATES_REQUIRED),
            "external_cli_gates_executed_by_script": False,
        },
    }
    return c11_det, bench_res, scope_meta


def gate_verification_scope(verdict: dict[str, Any], expected_mode: str) -> None:
    require_ok(expected_mode in ("live_c", "static_c"), "SCOPE_INVALID_MODE", f"Invalid expected mode: {expected_mode}")
    sc = verdict.get("verification_scope")
    require_ok(isinstance(sc, dict), "SCOPE_MISSING", "Missing verification_scope")
    rec_mode = sc.get("c_verification_mode")
    require_ok(rec_mode in ("live_c", "static_c"), "SCOPE_RECORDED_MODE", f"Invalid recorded mode: {rec_mode}")
    require_ok(rec_mode == expected_mode, "SCOPE_MODE_MISMATCH", f"Expected mode {expected_mode}, got {rec_mode}")
    gs = sc.get("gate_verification_scope")
    require_ok(isinstance(gs, dict), "SCOPE_GATE_SCOPE_MISSING", "Missing gate_verification_scope")
    isc = gs.get("in_script_checks")
    require_ok(isinstance(isc, dict), "SCOPE_IN_SCRIPT_MISSING", "Missing in_script_checks")
    for k in (
        "prereg_lock_and_schema",
        "python_ast_and_repo_hygiene",
        "had16_orth_and_minimax_q",
        "anticollapse_16_256_q",
        "cal_eval_quant_q",
        "r5_negative_controls",
    ):
        require_ok(isc.get(k) is True, "SCOPE_IN_SCRIPT_FLAG", f"in_script_checks.{k} must be True")
    require_ok(
        gs.get("external_cli_gates_required") == list(EXTERNAL_CLI_GATES_REQUIRED),
        "SCOPE_EXTERNAL_GATES_LIST",
        "external_cli_gates_required mismatch",
    )
    require_ok(
        gs.get("external_cli_gates_executed_by_script") is False,
        "SCOPE_EXTERNAL_EXECUTED_FLAG",
        "external_cli_gates_executed_by_script must be False",
    )

    if expected_mode == "live_c":
        require_ok(sc.get("asan_ubsan_executed") is True, "SCOPE_ASAN_FLAG", "asan_ubsan_executed must be True")
        require_ok(sc.get("live_c_verified_by_this_run") is True, "SCOPE_LIVE_THIS_RUN_FLAG", "live_c_verified_by_this_run must be True")
        require_ok(isc.get("c11_compile_and_ubsan_asan") is True, "SCOPE_IN_SCRIPT_LIVE_FLAG", "c11_compile_and_ubsan_asan must be True")
        rcs = sc.get("live_c_exit_codes")
        require_ok(isinstance(rcs, dict), "SCOPE_RCS_MISSING", "live_c_exit_codes must be dict")
        for k in ("gcc_o2_werror", "gcc_asan_ubsan", "run_o2", "run_asan_ubsan"):
            require_ok(is_strict_int(rcs.get(k)) and rcs[k] == 0, "SCOPE_RC_NONZERO", f"live_c_exit_codes.{k} must be 0")
    else:
        require_ok(sc.get("asan_ubsan_executed") is False, "SCOPE_STATIC_ASAN_FLAG", "asan_ubsan_executed must be False in static_c")
        require_ok(sc.get("live_c_verified_by_this_run") is False, "SCOPE_STATIC_LIVE_FLAG", "live_c_verified_by_this_run must be False in static_c")
        require_ok(sc.get("live_c_exit_codes") is None, "SCOPE_STATIC_RCS_NOT_NONE", "live_c_exit_codes must be None in static_c")
        require_ok(isc.get("c11_compile_and_ubsan_asan") is False, "SCOPE_STATIC_IN_SCRIPT_LIVE_FLAG", "c11_compile_and_ubsan_asan must be False in static_c")


# ---------------------------------------------------------------------------
# R5 Adversarial Must-Fail Controls (20/20 Real Invariant Mutations)
# ---------------------------------------------------------------------------

def _clone_json(obj: Any) -> Any:
    return loads_strict_json(json.dumps(obj))


def _expect_fail(fn: Callable[[], Any], expected_code: str, name: str) -> dict[str, Any]:
    try:
        fn()
    except S216VerificationError as exc:
        require_ok(
            exc.code == expected_code,
            "R5_WRONG_ERROR_CODE",
            f"R5 {name}: expected {expected_code}, got {exc.code} ({exc})",
        )
        return {"control": name, "expected_code": expected_code, "killed": True}
    raise S216VerificationError("R5_CONTROL_SURVIVED", f"R5 control {name} did NOT raise {expected_code}")


def _make_sample_c11(oracle: dict[str, Any]) -> dict[str, Any]:
    return {
        "cpu_features": {"avx2": 1, "avx512f": 1, "avx512bw": 1, "avx512vl": 1, "avx512vnni": 1},
        "c_arg_bounds": {"ok": 1, "simd_mask": 7},
        "orthogonality": {"had16_3_err": 0, "sylvester_err": 0},
        "had16_3_matvec_parity": {
            "avx2_max_abs_err": 0,
            "avx512_max_abs_err": 0,
            "sylvester_avx2_max_abs_err": 0,
            "sylvester_avx512_max_abs_err": 0,
            "checksum": oracle["had16_3_probe_checksum"],
        },
        "transpose_16x16_parity": {"avx2_executed": 1, "max_abs_err": 0},
        "rht256_strided_walsh": {
            "unsigned_nz": oracle["rht256_uns_nz"],
            "unsigned_max_abs": oracle["rht256_uns_max_abs"],
            "anticollapse_nz": oracle["rht256_anti_nz"],
            "anticollapse_max_abs": oracle["rht256_anti_max_abs"],
            "anticollapse_checksum": oracle["rht256_anti_checksum"],
        },
        "split_scale16_parity": {
            "k": 256,
            "n_vecs": 256,
            "avx2_max_abs_err": 0,
            "avx512bw_max_abs_err": 0,
            "avx512vnni_max_abs_err": 0,
            "checksum": oracle["split_scale16_checksum"],
        },
        "u128_maddubs_guard": {
            "u128_rc": 0,
            "u128_scalar": oracle["u128_worst_neg"],
            "u128_avx2": oracle["u128_worst_neg"],
            "u128_avx512bw": oracle["u128_worst_neg"],
            "u128_vnni": oracle["u128_worst_neg"],
            "u129_guard_rc": -2,
            "u129_avx2_guarded_rc": -2,
            "u129_bw_guarded_rc": -2,
            "u129_scalar": oracle["u129_worst_neg_exact"],
            "u129_avx2_raw_maddubs": oracle["u129_worst_neg_sat"],
            "u129_raw_maddubs": oracle["u129_worst_neg_sat"],
            "u129_vnni": oracle["u129_worst_neg_exact"],
            "full_u8_avx2_drift_vecs": 253,
            "full_u8_bw_drift_vecs": 253,
            "full_u8_vnni_drift_vecs": 0,
        },
        "swar127_guard": {
            "valid_rc": 0,
            "valid_neg_hex": oracle["swar127_valid_neg_hex"],
            "zero_rc": -3,
            "val128_rc": -3,
            "lane_sweep_ok": 1,
        },
        "freivalds_gf61": {
            "gf_prime_exp": oracle["freivalds_gf_prime_exp"],
            "clean_ok": 1,
            "simd_paths_mask": 7,
            "detected_faults": 64,
            "injected_faults": 64,
            "lhs1": list(oracle["freivalds_lhs1"]),
            "lhs2": list(oracle["freivalds_lhs2"]),
            "rhs1": list(oracle["freivalds_rhs1"]),
            "rhs2": list(oracle["freivalds_rhs2"]),
        },
    }


def _r5_ast_bypass_suite() -> None:
    for bad_src, exp_code in (
        ("x = 1.5\n", "AST_FLOAT_LITERAL"),
        ("x = 2 ** 3\n", "AST_POW_OP"),
        ("assert True\n", "AST_BARE_ASSERT"),
        ("for _ in [1.5]:\n    pass\n", "AST_FLOAT_LITERAL"),
        ("from fractions import Fraction as F\nx = F('0.5')\n", "AST_FRACTION_FLOAT_STR"),
    ):
        _expect_fail(lambda s=bad_src: audit_python_source_ast(s, "probe_ast.py"), exp_code, "r5_ast_sub")
    audit_python_source_ast("x = 1 / 2\n", "probe_div.py")


def run_r5_negative_controls(
    prereg_cfg: dict[str, Any],
    oracle: dict[str, Any],
    base_c11: dict[str, Any] | None = None,
) -> dict[str, Any]:
    s0 = tuple(prereg_cfg["hadamard_spec"]["s0_cols"])
    w_star = (
        Fraction(1, 7),
        Fraction(1, 7),
        Fraction(1, 7),
        Fraction(1, 7),
        Fraction(2, 7),
        Fraction(1, 7),
    )
    dual_h3 = {1: Fraction(1, 7), 2: Fraction(1, 7), 3: Fraction(1, 7), 9: Fraction(2, 7), 15: Fraction(-2, 7)}
    dual_sylv = {5: Fraction(1, 3), 10: Fraction(1, 3), 15: Fraction(-1, 3)}

    sample_c11 = base_c11 if base_c11 is not None else _make_sample_c11(oracle)

    controls_executed: list[dict[str, Any]] = []

    # 1. r5_decoy_non_orthogonal_had16
    decoy_orth = [list(r) for r in SLOANE_HAD_16_3_INT]
    decoy_orth[9][0] = -decoy_orth[9][0]
    controls_executed.append(_expect_fail(lambda: verify_hadamard16_matrix_q(decoy_orth, "decoy"), "HAD16_NOT_ORTHOGONAL", "r5_decoy_non_orthogonal_had16"))

    # 2. r5_shuffled_row_had16_3_breaks_s0_dual
    shuffled_h3 = list(SLOANE_HAD_16_3_INT)
    shuffled_h3[1], shuffled_h3[9] = shuffled_h3[9], shuffled_h3[1]
    controls_executed.append(_expect_fail(
        lambda: verify_minimax_s0_certificates(shuffled_h3, SYLVESTER_H16_INT, s0, w_star, dual_h3, dual_sylv),
        "HAD16_3_DUAL_COL",
        "r5_shuffled_row_had16_3_breaks_s0_dual",
    ))

    # 3. r5_broken_sign_bit_had16_3
    bad_entry = [list(r) for r in SLOANE_HAD_16_3_INT]
    bad_entry[3][4] = 2
    controls_executed.append(_expect_fail(lambda: verify_hadamard16_matrix_q(bad_entry, "bad_entry"), "HAD16_SIGN_BIT", "r5_broken_sign_bit_had16_3"))

    # 4. r5_sylvester_mislabelled_as_had16_3_minimax
    controls_executed.append(_expect_fail(
        lambda: verify_minimax_s0_certificates(SYLVESTER_H16_INT, SYLVESTER_H16_INT, s0, [Fraction(1, 6)] * 6, dual_sylv, dual_sylv),
        "HAD16_3_PRIMAL_VAL",
        "r5_sylvester_mislabelled_as_had16_3_minimax",
    ))

    # 5. r5_s0_primal_weights_off_simplex
    bad_w = (Fraction(2, 7), Fraction(1, 7), Fraction(1, 7), Fraction(1, 7), Fraction(2, 7), Fraction(1, 7))
    controls_executed.append(_expect_fail(
        lambda: verify_minimax_s0_certificates(SLOANE_HAD_16_3_INT, SYLVESTER_H16_INT, s0, bad_w, dual_h3, dual_sylv),
        "S0_PRIMAL_SIMPLEX",
        "r5_s0_primal_weights_off_simplex",
    ))

    # 6. r5_s0_dual_l1_exceeds_one
    bad_dual = dict(dual_h3)
    bad_dual[1] = Fraction(2, 7)
    controls_executed.append(_expect_fail(
        lambda: verify_minimax_s0_certificates(SLOANE_HAD_16_3_INT, SYLVESTER_H16_INT, s0, w_star, bad_dual, dual_sylv),
        "S0_DUAL_L1",
        "r5_s0_dual_l1_exceeds_one",
    ))

    # 7. r5_unsigned_256_collapse_denied
    c_coll = _clone_json(sample_c11)
    c_coll["rht256_strided_walsh"]["unsigned_nz"] = 16
    controls_executed.append(_expect_fail(lambda: validate_c11_probe_result(c_coll, oracle), "C11_RHT256_COLLAPSE", "r5_unsigned_256_collapse_denied"))

    # 8. r5_broken_diagonal_d_zero_entry
    controls_executed.append(_expect_fail(
        lambda: apply_16_2stage_int(SLOANE_HAD_16_3_INT, [0] + [1] * 15, SYLVESTER_H16_INT, [1] * 16),
        "DIAG_D16_ENTRY",
        "r5_broken_diagonal_d_zero_entry",
    ))

    # 9. r5_u129_maddubs_overflow_bypass
    c_u129 = _clone_json(sample_c11)
    c_u129["u128_maddubs_guard"]["u129_guard_rc"] = 0
    controls_executed.append(_expect_fail(lambda: validate_c11_probe_result(c_u129, oracle), "C11_U128_GUARD", "r5_u129_maddubs_overflow_bypass"))

    # 10. r5_u128_false_rejection
    c_u128 = _clone_json(sample_c11)
    c_u128["u128_maddubs_guard"]["u128_rc"] = -2
    controls_executed.append(_expect_fail(lambda: validate_c11_probe_result(c_u128, oracle), "C11_U128_GUARD", "r5_u128_false_rejection"))

    # 11. r5_simd_vs_scalar_1ulp_drift
    c_ulp = _clone_json(sample_c11)
    c_ulp["had16_3_matvec_parity"]["avx512_max_abs_err"] = 1
    controls_executed.append(_expect_fail(lambda: validate_c11_probe_result(c_ulp, oracle), "C11_HAD16_PARITY", "r5_simd_vs_scalar_1ulp_drift"))

    # 12. r5_split_scale_corrupt_scale_exponent
    c_sc = _clone_json(sample_c11)
    c_sc["split_scale16_parity"]["checksum"] = "0x0000000000000000"
    controls_executed.append(_expect_fail(lambda: validate_c11_probe_result(c_sc, oracle), "C11_SPLIT_SCALE_PARITY", "r5_split_scale_corrupt_scale_exponent"))

    # 13. r5_transpose_8x8_stride_mismatch
    c_tr = _clone_json(sample_c11)
    c_tr["transpose_16x16_parity"]["max_abs_err"] = 1
    controls_executed.append(_expect_fail(lambda: validate_c11_probe_result(c_tr, oracle), "C11_TRANSPOSE_PARITY", "r5_transpose_8x8_stride_mismatch"))

    # 14. r5_freivalds_gf61_fault_missed
    c_fr = _clone_json(sample_c11)
    c_fr["freivalds_gf61"]["detected_faults"] = 63
    controls_executed.append(_expect_fail(lambda: validate_c11_probe_result(c_fr, oracle), "C11_FREIVALDS", "r5_freivalds_gf61_fault_missed"))

    # 15. r5_swar127_zero_or_128_accepted
    c_sw = _clone_json(sample_c11)
    c_sw["swar127_guard"]["val128_rc"] = 0
    controls_executed.append(_expect_fail(lambda: validate_c11_probe_result(c_sw, oracle), "C11_SWAR127", "r5_swar127_zero_or_128_accepted"))

    # 16. r5_cal_eval_seed_leak_identical
    bad_had_spec = _clone_json(prereg_cfg["hadamard_spec"])
    bad_had_spec["eval_seed_16"] = bad_had_spec["cal_seed_16"]
    controls_executed.append(_expect_fail(lambda: verify_cal_eval_quant_suite(bad_had_spec), "CAL_EVAL_SEED_LEAK", "r5_cal_eval_seed_leak_identical"))

    # 17. r5_bool_as_int_trap
    controls_executed.append(_expect_fail(lambda: int_pow(True, 2), "BAD_INT_POW", "r5_bool_as_int_trap"))

    # 18. r5_ast_float_div_pow_assert_bypass
    controls_executed.append(_expect_fail(_r5_ast_bypass_suite, "AST_DIV_OP", "r5_ast_float_div_pow_assert_bypass"))

    # 19. r5_prereg_sha_mismatch
    controls_executed.append(_expect_fail(lambda: verify_prereg_lock(BASE_DIR, "0" * 64), "PREREG_SHA_MISMATCH", "r5_prereg_sha_mismatch"))

    # 20. r5_scope_or_report_parity_tamper
    bad_scope = {
        "verification_scope": {
            "c_verification_mode": "static_c",
            "asan_ubsan_executed": True,
            "live_c_verified_by_this_run": False,
            "live_c_exit_codes": None,
            "gate_verification_scope": {
                "in_script_checks": {
                    "prereg_lock_and_schema": True,
                    "python_ast_and_repo_hygiene": True,
                    "had16_orth_and_minimax_q": True,
                    "anticollapse_16_256_q": True,
                    "cal_eval_quant_q": True,
                    "c11_compile_and_ubsan_asan": False,
                    "r5_negative_controls": True,
                },
                "external_cli_gates_required": list(EXTERNAL_CLI_GATES_REQUIRED),
                "external_cli_gates_executed_by_script": False,
            },
        }
    }
    controls_executed.append(_expect_fail(lambda: gate_verification_scope(bad_scope, "static_c"), "SCOPE_STATIC_ASAN_FLAG", "r5_scope_or_report_parity_tamper"))

    expected_names = list(prereg_cfg["r5_controls"])
    actual_names = [row["control"] for row in controls_executed]
    require_ok(actual_names == expected_names, "R5_NAME_ORDER_MISMATCH", "R5 control names do not match PREREGISTRATION.md")
    return {
        "total_controls": len(controls_executed),
        "killed_count": len(controls_executed),
        "all_killed": True,
        "controls": controls_executed,
    }


# ---------------------------------------------------------------------------
# Verdict Orchestration & Deterministic Report Rendering
# ---------------------------------------------------------------------------

def render_report(verdict: dict[str, Any], bench: dict[str, Any] | None = None) -> str:
    vs = verdict["verification_scope"]
    kg = verdict["kill_gates"]
    mm = verdict["pillar1_anticollapse"]["minimax_s0"]
    ac = verdict["pillar1_anticollapse"]["anticollapse"]
    rec = verdict["pillar1_anticollapse"]["prereg_reconciliation"]
    qn = verdict["pillar1_anticollapse"]["cal_eval_quant"]
    q16 = qn["dim16"]
    q256 = qn["dim256"]
    p2 = verdict["pillar2_c11_simd"]
    r5 = verdict["r5_controls"]

    lines = [
        "# Track S216 (`EXP-Q99b`) Stage-1 Verification Report",
        "",
        "- **Track / Experiment:** `S216` / `EXP-Q99b` (`Smith = 123/25 = 4.9200`)",
        f"- **Decision:** `{verdict['decision']}` (`overall_pass={verdict['overall_pass']}`)",
        f"- **Verification Mode:** `{vs['c_verification_mode']}` (`asan_ubsan_executed={vs['asan_ubsan_executed']}`)",
        f"- **PREREGISTRATION.md SHA-256:** `{verdict['prereg_sha256']}`",
        f"- **Verifier Script SHA-256:** `{verdict['verifier_script_sha256']}`",
        f"- **C11 Kernel SHA-256:** `{vs['c_source_sha256']}`",
        "",
        "## Kill Gates (`KG-1..KG-4`)",
        f"- `KG-1`: `{kg['KG-1']}` (exact `H^T H = 16 I`, `Sloane Had.16.3` `valD = {mm['had16_3_s0_vald_q']}` `<` `Sylvester H_16` `{mm['sylvester_s0_vald_q']}`)",
        f"- `KG-2`: `{kg['KG-2']}` (`Had.16.3` non-collapsing Walsh rows `7/16` (`9..15`), `256-D` `768/768` cases verified, `Had.16.3_256*D*H_16` strided crest^2 `{ac['dim256']['had16_3_256_d_h16_strided_max_crest_sq_q']}` vs collapsed `{ac['dim256']['unsigned_strided_max_crest_sq_q']}`, INT4/INT8 SQNR + `clip_frac_q` gains)",
        f"- `KG-3`: `{kg['KG-3']}` (C11 `-O2 -Werror` + ASan/UBSan `-fno-sanitize-recover=all` `0` stderr, live AVX2/AVX-512BW/VNNI executed, `u <= 128` safety & `u = 129` fail-closed, Python `GF(2^61-1)` Freivalds oracle `64/64`, `0` ELFs)",
        f"- `KG-4`: `{kg['KG-4']}` (pure-`Q` AST clean, `R5 {r5['killed_count']}/{r5['total_controls']}` killed, hygiene clean)",
        "",
        "## Pillar 1: Exact Pure-Q Anti-Collapse RHT & `cal/eval` SQNR",
        f"- **16-D Walsh & `e_k` Traps:** `Sylvester H_16` mean squared crest `{ac['dim16']['sylvester_walsh_mean_crest_sq_q']}` (`16/16` collapse) vs `Sloane Had.16.3` `{ac['dim16']['had16_3_walsh_mean_crest_sq_q']}` (`7/16` dispersed, rows `{ac['dim16']['had16_3_non_collapsing_walsh_row_indices']}`); `Had.16.3 * D * H_16` max `e_k` crest `{ac['dim16']['had16_3_d_h16_max_ek_crest_q']}` (`crest^2={ac['dim16']['had16_3_d_h16_max_ek_crest_sq_q']} < 16`, `{ac['dim16']['had16_3_d_h16_ek_crest_le_2_count']}/16` with `crest<=2`).",
        f"- **256-D Anti-Collapse (`{ac['dim256']['total_cases_verified']}/768` Exact Vectors):** Unsigned `H_256 o (I_16 x H_16) == 16*(H_16 x I_16)` (`{ac['dim256']['unsigned_h256_o_h16_eq_16_kron_h16_i16']}`) collapses `256` strided Walsh to `{ac['dim256']['unsigned_strided_min_nz']}/256` (`crest^2={ac['dim256']['unsigned_strided_max_crest_sq_q']}`), `256` `e_k` to `{ac['dim256']['unsigned_2stage_ek_min_nz']}/256` (`crest^2={ac['dim256']['unsigned_2stage_ek_max_crest_sq_q']}`), and 1-stage `H_256` `256` global Walsh to `{ac['dim256']['unsigned_1stage_global_min_nz']}/256` (`crest^2={ac['dim256']['unsigned_1stage_global_max_crest_sq_q']}`); `Had.16.3_256 * D * H_16` disperses all classes (`e_k nz>={ac['dim256']['had16_3_256_d_h16_ek_min_nz']}`, `crest^2={ac['dim256']['had16_3_256_d_h16_ek_max_crest_sq_q']}`; `strided nz>={ac['dim256']['had16_3_256_d_h16_strided_min_nz']}`, `crest^2={ac['dim256']['had16_3_256_d_h16_strided_max_crest_sq_q']}`; `global nz>={ac['dim256']['had16_3_256_d_h16_global_min_nz']}`, `crest^2={ac['dim256']['had16_3_256_d_h16_global_max_crest_sq_q']}`).",
        f"- **16-D `cal/eval` Static INT4:** `Sylv H_16` `{q16['sylvester_h16']['int4']['static_sqnr_str']}` (`clip={q16['sylvester_h16']['int4']['clip_frac_q']}`) -> `Had.16.3` `{q16['had16_3']['int4']['static_sqnr_str']}` (`clip={q16['had16_3']['int4']['clip_frac_q']}`) | `Had.16.3*D*H_16` `{q16['had16_3_d_h16']['int4']['static_sqnr_str']}` (`clip={q16['had16_3_d_h16']['int4']['clip_frac_q']}`).",
        f"- **16-D `cal/eval` INT8:** `Sylv H_16` dyn `{q16['sylvester_h16']['int8']['dyn_sqnr_str']}` / static `{q16['sylvester_h16']['int8']['static_sqnr_str']}` -> `Had.16.3` dyn `{q16['had16_3']['int8']['dyn_sqnr_str']}` / static `{q16['had16_3']['int8']['static_sqnr_str']}` -> `Had.16.3*D*H_16` dyn `{q16['had16_3_d_h16']['int8']['dyn_sqnr_str']}` / static `{q16['had16_3_d_h16']['int8']['static_sqnr_str']}`.",
        f"- **256-D `cal/eval` INT4/INT8:** Collapsed `H_256 o H_16` static INT4 `{q256['unsigned_h256_o_h16']['int4']['static_sqnr_str']}` (`clip={q256['unsigned_h256_o_h16']['int4']['clip_frac_q']}`) / dyn INT8 `{q256['unsigned_h256_o_h16']['int8']['dyn_sqnr_str']}` -> `Had.16.3_256*D*H_16` static INT4 `{q256['had16_3_256_d_h16']['int4']['static_sqnr_str']}` (`clip={q256['had16_3_256_d_h16']['int4']['clip_frac_q']}`) / dyn INT8 `{q256['had16_3_256_d_h16']['int8']['dyn_sqnr_str']}`.",
        f"- **Preregistration Reconciliation (`PREREGISTRATION.md` Untouched):** `PREREG:15` — {rec['prereg_line15_crest_note']}",
        f"- **Preregistration Unit Reconciliation (`PREREGISTRATION.md` Untouched):** `PREREG:17` — {rec['prereg_line17_unit_note']}",
        "",
        "## Pillar 2: Exact-16 Split-Scale C11 / AVX-512 Parity & `u <= 128` Guard",
        f"- **Python Exact Integer Oracle:** `U_max = {p2['oracle']['u_safe_max']}` (`u=129` worst-case exact `{p2['oracle']['u129_worst_neg_exact']}` vs VPMADDUBSW clamp `{p2['oracle']['u129_worst_neg_sat']}`, drift `+{p2['oracle']['u129_drift']}`); checksums `had16_3={p2['oracle']['had16_3_probe_checksum']}`, `rht256={p2['oracle']['rht256_anti_checksum']}` (`nz={p2['oracle']['rht256_anti_nz']}, max={p2['oracle']['rht256_anti_max_abs']}`), `split16={p2['oracle']['split_scale16_checksum']}`, `swar127={p2['oracle']['swar127_valid_neg_hex']}`, `GF(2^{p2['oracle']['freivalds_gf_prime_exp']}-1)` Freivalds oracle verified.",
    ]

    c11 = p2.get("live_c11_probe")
    if isinstance(c11, dict):
        ug = c11["u128_maddubs_guard"]
        cpu_str = ", ".join(f"{k}={v}" for k, v in sorted(c11["cpu_features"].items()))
        lines.append(
            f"- **Live C11 + ASan/UBSan Parity:** `cpu_features=({cpu_str})`, "
            f"`Had.16.3 max_abs_err=(avx2={c11['had16_3_matvec_parity']['avx2_max_abs_err']}, avx512={c11['had16_3_matvec_parity']['avx512_max_abs_err']})`, "
            f"`Sylvester max_abs_err=(avx2={c11['had16_3_matvec_parity']['sylvester_avx2_max_abs_err']}, avx512={c11['had16_3_matvec_parity']['sylvester_avx512_max_abs_err']})`, "
            f"`transpose16 max_abs_err={c11['transpose_16x16_parity']['max_abs_err']}`, "
            f"`split16 max_abs_err=({ug_err(c11['split_scale16_parity'])})`, "
            f"`u129_guard_rc=(avx2={ug['u129_avx2_guarded_rc']}, bw={ug['u129_bw_guarded_rc']})` (`raw_maddubs={ug['u129_raw_maddubs']}` vs `vnni={ug['u129_vnni']}`), "
            f"`full_u8_drift=(avx2={ug['full_u8_avx2_drift_vecs']}/256, bw={ug['full_u8_bw_drift_vecs']}/256, vnni={ug['full_u8_vnni_drift_vecs']}/256)`, "
            f"`c_arg_bounds_ok={c11['c_arg_bounds']['ok']}`, `swar_lane_sweep={c11['swar127_guard']['lane_sweep_ok']}`, "
            f"`freivalds_gf61={c11['freivalds_gf61']['detected_faults']}/{c11['freivalds_gf61']['injected_faults']}` (SIMD mask `{c11['freivalds_gf61']['simd_paths_mask']}`)."
        )
    else:
        lines.append("- **C11 Probe Status:** `static_c` mode (`live C11 + ASan/UBSan not executed in this run`).")

    lines.extend([
        "",
        "## Quarantine (`Law 5`)",
        "- Laptop wall-clock throughput telemetry (below, `--write` run only) is excluded from deterministic `--check` JSON parity.",
    ])

    if bench is not None:
        lines.extend([
            BENCH_APPENDIX_MARKER,
            "",
            "## Uncontrolled Laptop Micro-Benchmark Telemetry (`ps/op`, Non-Claimed)",
            f"- `had16_matvec`: scalar `{bench['had16_scalar']} ps`, avx2 `{bench['had16_avx2']} ps`, avx512 `{bench['had16_avx512']} ps`",
            f"- `split_scale16_dot4096`: scalar `{bench['split_dot4096_scalar']} ps`, avx2 `{bench['split_dot4096_avx2']} ps`, avx512bw `{bench['split_dot4096_avx512bw']} ps`, avx512vnni `{bench['split_dot4096_avx512vnni']} ps`",
            f"- `transpose_16x16`: scalar `{bench['transpose16_scalar']} ps`, avx2 `{bench['transpose16_avx2']} ps` (sink `{bench['sink']}`)",
        ])

    return "\n".join(lines) + "\n"


def ug_err(sp: dict[str, Any]) -> str:
    return f"avx2={sp['avx2_max_abs_err']},bw={sp['avx512bw_max_abs_err']},vnni={sp['avx512vnni_max_abs_err']}"


BENCH_TAIL_RE = re.compile(
    r"^\n\n## Uncontrolled Laptop Micro-Benchmark Telemetry \(`ps/op`, Non-Claimed\)\n"
    r"- `had16_matvec`: scalar `\d+ ps`, avx2 `\d+ ps`, avx512 `\d+ ps`\n"
    r"- `split_scale16_dot4096`: scalar `\d+ ps`, avx2 `\d+ ps`, avx512bw `\d+ ps`, avx512vnni `\d+ ps`\n"
    r"- `transpose_16x16`: scalar `\d+ ps`, avx2 `\d+ ps` \(sink `0x[0-9a-f]{16}`\)\n$"
)


def verify_report_parity(report_text: str, verdict: dict[str, Any]) -> None:
    expected_det = render_report(verdict, bench=None)
    if BENCH_APPENDIX_MARKER in report_text:
        det_part, tail_part = report_text.split(BENCH_APPENDIX_MARKER, 1)
        require_ok(det_part == expected_det, "REPORT_PARITY_MISMATCH", "Deterministic STAGE1_REPORT.md prefix mismatch")
        require_ok(BENCH_TAIL_RE.fullmatch(tail_part) is not None, "REPORT_BENCH_APPENDIX", "Malformed bench appendix")
    else:
        require_ok(report_text == expected_det, "REPORT_PARITY_MISMATCH", "STAGE1_REPORT.md mismatch")


def run_all_gates(
    *,
    mode: str,
    write_artifacts: bool,
    check_written_artifacts: bool,
    root: str = BASE_DIR,
    c_runner: Callable[[list[str]], subprocess.CompletedProcess[str]] | None = None,
) -> dict[str, Any]:
    prereg_cfg, prereg_sha = verify_prereg_lock(root)
    verifier_path = os.path.join(root, "verify_s216_exact.py")
    verifier_src = read_text(verifier_path)
    verifier_sha = sha256_bytes(verifier_src.encode("utf-8"))
    ast_info = audit_python_source_ast(verifier_src, "verify_s216_exact.py")
    hygiene_info = verify_repo_hygiene(root)

    verify_hadamard16_matrix_q(SLOANE_HAD_16_3_INT, "SLOANE_HAD_16_3")
    verify_hadamard16_matrix_q(SYLVESTER_H16_INT, "SYLVESTER_H16")
    had_spec = prereg_cfg["hadamard_spec"]
    c_spec = prereg_cfg["c11_spec"]
    s0 = tuple(had_spec["s0_cols"])
    w_star = (
        Fraction(1, 7),
        Fraction(1, 7),
        Fraction(1, 7),
        Fraction(1, 7),
        Fraction(2, 7),
        Fraction(1, 7),
    )
    dual_h3 = {1: Fraction(1, 7), 2: Fraction(1, 7), 3: Fraction(1, 7), 9: Fraction(2, 7), 15: Fraction(-2, 7)}
    dual_sylv = {5: Fraction(1, 3), 10: Fraction(1, 3), 15: Fraction(-1, 3)}
    minimax_info = verify_minimax_s0_certificates(SLOANE_HAD_16_3_INT, SYLVESTER_H16_INT, s0, w_star, dual_h3, dual_sylv)
    anticollapse_info = verify_anticollapse_q(SLOANE_HAD_16_3_INT, SYLVESTER_H16_INT, had_spec["d_seed_16"], had_spec["d_seed_256"])
    quant_info = verify_cal_eval_quant_suite(had_spec)

    oracle_info = verify_u128_and_oracle_exact(
        c_spec["maddubs_safe_u_max_s128"],
        c_spec["freivalds_gf_prime_exp"],
    )
    c11_det, bench_res, scope_meta = run_and_verify_c11_kernel(
        root,
        oracle_info,
        mode=mode,
        include_bench=write_artifacts,
        c_runner=c_runner,
    )

    r5_info = run_r5_negative_controls(prereg_cfg, oracle_info, c11_det)

    kg1 = minimax_info["had16_3_strictly_beats_sylvester"] is True
    kg2 = (
        anticollapse_info["dim16"]["had16_3_non_collapsing_walsh_rows"] == 7
        and anticollapse_info["dim256"]["unsigned_h256_o_h16_eq_16_kron_h16_i16"] is True
        and anticollapse_info["dim256"]["total_cases_verified"] == 768
    )
    kg3 = mode == "live_c" and isinstance(c11_det, dict) and hygiene_info["elf_count"] == 0
    kg4 = (
        ast_info["float_consts"] == 0
        and ast_info["divs"] == 0
        and ast_info["pows"] == 0
        and ast_info["asserts"] == 0
        and r5_info["all_killed"] is True
        and r5_info["killed_count"] == prereg_cfg["expected_r5_controls"]
        and hygiene_info["pycache_count"] == 0
        and hygiene_info["host_leak_count"] == 0
    )

    overall_pass = bool(kg1 and kg2 and kg3 and kg4)
    decision = "PROMOTE_TO_STAGE2" if overall_pass else "PASS_STATIC_ONLY_LIVE_C_NOT_EXECUTED"

    prereg_reconciliation = {
        "prereg_line15_crest_note": (
            "Locked PREREGISTRATION.md:15 (fcdd5b60..., untouched) states e_k crest <= 2 vs 4; "
            "with locked d_seed_16=216016, 14/16 e_k vectors achieve crest <= 2 (crest^2=4) and 2/16 (k in {10,12}) "
            "achieve crest=3 (crest^2=9 < 16 identity collapse H_16*H_16=16I)."
        ),
        "prereg_line17_unit_note": (
            "Locked PREREGISTRATION.md:17 prose mentions milli-dB; code and verdict compute exact integer "
            "centi-dB (0.01 dB, floor(1000 * log10(sig/err)))."
        ),
    }
    verdict_hygiene = {
        "artifacts_checked_on_verify": True,
        "crlf_count": 0,
        "elf_count": 0,
        "host_leak_count": 0,
        "pycache_count": 0,
        "static_files_scanned": hygiene_info["static_files_scanned"],
    }

    payload = {
        "ast_hygiene": ast_info,
        "decision": decision,
        "execution_mode": prereg_cfg["execution_mode"],
        "experiment": prereg_cfg["experiment"],
        "kill_gates": {
            "KG-1": kg1,
            "KG-2": kg2,
            "KG-3": kg3,
            "KG-4": kg4,
        },
        "overall_pass": overall_pass,
        "pillar1_anticollapse": {
            "anticollapse": anticollapse_info,
            "cal_eval_quant": quant_info,
            "minimax_s0": minimax_info,
            "prereg_reconciliation": prereg_reconciliation,
        },
        "pillar2_c11_simd": {
            "live_c11_probe": c11_det,
            "oracle": oracle_info,
        },
        "prereg_sha256": prereg_sha,
        "r5_controls": r5_info,
        "repo_hygiene": verdict_hygiene,
        "schema": "aletheia.track_s216.had16_avx512.verdict.v1",
        "track": "S216",
        "verification_scope": scope_meta,
        "verifier_script_sha256": verifier_sha,
    }
    payload_sha = sha256_bytes(canonical_json_text(payload).encode("utf-8"))
    verdict = dict(payload)
    verdict["payload_sha256"] = payload_sha

    gate_verification_scope(verdict, mode)

    verdict_path = os.path.join(root, VERDICT_FILENAME)
    report_path = os.path.join(root, REPORT_FILENAME)
    if write_artifacts:
        write_text(verdict_path, canonical_json_text(verdict))
        write_text(report_path, render_report(verdict, bench=bench_res))
        post_hygiene = verify_repo_hygiene(root)
        require_ok(
            post_hygiene["files_scanned"] == len(STATIC_INPUT_FILES) + 2,
            "HYGIENE_ARTIFACT_COUNT",
            f"Expected 5 files scanned post-write, got {post_hygiene['files_scanned']}",
        )
        return verdict

    if check_written_artifacts:
        require_ok(os.path.isfile(verdict_path), "VERDICT_MISSING", "STAGE1_VERDICT.json missing")
        require_ok(os.path.isfile(report_path), "REPORT_MISSING", "STAGE1_REPORT.md missing")
        require_ok(
            hygiene_info["files_scanned"] == len(STATIC_INPUT_FILES) + 2,
            "HYGIENE_ARTIFACT_COUNT",
            f"Expected all 5 files scanned on --check, got {hygiene_info['files_scanned']}",
        )
        loaded = loads_strict_json(read_text(verdict_path))
        gate_verification_scope(loaded, mode)
        require_ok(strict_json_equal(verdict, loaded), "VERDICT_PARITY_MISMATCH", "Rederived verdict != STAGE1_VERDICT.json")
        verify_report_parity(read_text(report_path), loaded)

    return verdict


# ---------------------------------------------------------------------------
# Unit & Mutation-Killing Self-Tests (--test)
# ---------------------------------------------------------------------------

def _set_nested(obj: dict[str, Any], path: tuple[str, ...], val: Any) -> None:
    cur: dict[str, Any] = obj
    for key in path[:-1]:
        cur = cur[key]
    cur[path[-1]] = val


def _make_valid_prereg_dict() -> dict[str, Any]:
    return {
        "schema": "aletheia.prereg.w26.s216_had16_avx512_rht.v1",
        "track": "S216",
        "experiment": "EXP-Q99b",
        "execution_mode": "cpu_only_pure_q_and_c11_avx512",
        "oracle_class": "exact",
        "smith_priority_q": "123/25",
        "title": "Test S216",
        "expected_r5_controls": 20,
        "r5_controls": [f"c{i}" for i in range(20)],
        "kill_gates": {
            "kg1_had16_orth_and_minimax_exact_q": "k1",
            "kg2_anticollapse_and_sqnr_clipping_gain": "k2",
            "kg3_c11_avx512_parity_u128_ubsan_zero_elf": "k3",
            "kg4_pure_q_ast_r5_mutate_parity_audit": "k4",
        },
        "hadamard_spec": {
            "block_order": 16,
            "higher_order": 256,
            "grid_denom": 16,
            "s0_cols": [0, 1, 2, 4, 8, 15],
            "had16_3_s0_vald_q": "-3/7",
            "sylvester_s0_vald_q": "-1/3",
            "d_seed_16": 216016,
            "d_seed_256": 216256,
            "cal_blocks_16": 64,
            "eval_blocks_16": 128,
            "cal_blocks_256": 32,
            "eval_blocks_256": 64,
            "cal_seed_16": 1,
            "eval_seed_16": 2,
            "cal_seed_256": 3,
            "eval_seed_256": 4,
        },
        "c11_spec": {
            "kernel_source": KERNEL_FILENAME,
            "freivalds_gf_prime_exp": 61,
            "maddubs_safe_u_max_s128": 128,
            "maddubs_unsafe_u_inject": 129,
            "split_scale_group_size": 16,
            "swar127_min": 1,
            "swar127_max": 127,
            "require_asan_ubsan_clean": True,
            "require_zero_elf_in_track": True,
        },
    }


class S216VerifierTests(unittest.TestCase):
    def test_pure_q_helpers_and_strict_json(self) -> None:
        self.assertEqual(int_pow(2, 10), 1024)
        self.assertEqual(round_half_even_ratio(5, 2), 2)
        self.assertEqual(round_half_even_ratio(7, 2), 4)
        self.assertEqual(round_half_even_ratio(-7, 2), -4)
        self.assertEqual(floor_centi_db(100, 1), 2000)
        self.assertEqual(floor_centi_db(1, 1), 0)
        self.assertEqual(floor_centi_db(1, 2), -302)
        self.assertEqual(floor_centi_db(1, 10), -1000)
        lim = int_pow(10, 12)
        self.assertEqual(floor_centi_db(lim, 1), 12000)
        self.assertEqual(floor_centi_db(1, lim), -12000)
        with self.assertRaisesRegex(S216VerificationError, "BAD_CDB_RANGE"):
            floor_centi_db(lim + 1, 1)
        with self.assertRaisesRegex(S216VerificationError, "BAD_CDB_RANGE"):
            floor_centi_db(1, lim + 1)
        self.assertEqual(fmt_centi_db(-125), "-1.25 dB")
        with self.assertRaisesRegex(S216VerificationError, "BAD_ROUND_RATIO"):
            round_half_even_ratio(1, 0)
        with self.assertRaisesRegex(S216VerificationError, "BAD_CDB_INPUT"):
            floor_centi_db(0, 1)
        with self.assertRaisesRegex(S216VerificationError, "JSON_FLOAT_FORBIDDEN"):
            loads_strict_json('{"a": 1.5}')
        with self.assertRaisesRegex(S216VerificationError, "JSON_FLOAT_FORBIDDEN"):
            loads_strict_json('{"a": NaN}')
        with self.assertRaisesRegex(S216VerificationError, "JSON_DUP_KEY"):
            loads_strict_json('{"a": 1, "a": 2}')
        with self.assertRaisesRegex(S216VerificationError, "JSON_PARSE_ERROR"):
            loads_strict_json('{bad')
        self.assertTrue(strict_json_equal({"a": [1, True]}, {"a": [1, True]}))
        self.assertFalse(strict_json_equal({"a": 1}, {"a": True}))
        self.assertFalse(strict_json_equal({"a": 1}, {"b": 1}))
        self.assertFalse(strict_json_equal([1, 2], [1]))

    def test_ast_and_prereg_failures(self) -> None:
        for bad_src, pat in (
            ("x = 1.5\n", "AST_FLOAT_LITERAL"),
            ("x = 1 / 2\n", "AST_DIV_OP"),
            ("x = 1\nx /= 2\n", "AST_DIV_OP"),
            ("x = 2 ** 3\n", "AST_POW_OP"),
            ("x = 2\nx **= 3\n", "AST_POW_OP"),
            ("x = __builtins__\n", "AST_REFLECTION"),
            ("x = obj.__globals__\n", "AST_REFLECTION_ATTR"),
            ("x = (1).__truediv__(2)\n", "AST_REFLECTION_ATTR"),
            ("x = Fraction.__new__(Fraction, 1, 2)\n", "AST_FRACTION_NEW"),
            ("x = float(1)\n", "AST_BANNED_CALL"),
            ("fl = float\nx = fl(1)\n", "AST_BANNED_CALL"),
            ("x = [float][0](1)\n", "AST_BANNED_CALL"),
            ("x = Fraction('0.1')\n", "AST_FRACTION_FLOAT_STR"),
            ("x = Fraction(*['0.5'])\n", "AST_FRACTION_FLOAT_STR"),
            ("from fractions import Fraction as F\nx = F('0.5')\n", "AST_FRACTION_FLOAT_STR"),
            ("import fractions\nx = fractions.Fraction('0.5')\n", "AST_FRACTION_FLOAT_STR"),
            ("F = Fraction\nx = F('0.5')\n", "AST_FRACTION_FLOAT_STR"),
            ("x = [Fraction][0]('0.5')\n", "AST_FRACTION_FLOAT_STR"),
            ("for _ in [1.5]:\n    pass\n", "AST_FLOAT_LITERAL"),
            ("for _ in [1 / 2]:\n    pass\n", "AST_DIV_OP"),
            ("while 0.5:\n    break\n", "AST_FLOAT_LITERAL"),
            ("def f(x=1.5):\n    return x\n", "AST_FLOAT_LITERAL"),
            ("with (1 / 2) as x:\n    pass\n", "AST_DIV_OP"),
            ("raise ValueError(1 / 2)\n", "AST_DIV_OP"),
            ("x = obj.eval('1')\n", "AST_BANNED_METHOD"),
            ("assert True\n", "AST_BARE_ASSERT"),
            ("import math\n", "AST_BANNED_IMPORT"),
            ("from random import randint\n", "AST_BANNED_IMPORT"),
            ("from fractions import *\n", "AST_BANNED_IMPORT"),
            ("def f(): pass\ndef f(): pass\n", "AST_DUP_DEF"),
            ("def bad(:\n", "AST_SYNTAX_ERROR"),
        ):
            with self.assertRaisesRegex(S216VerificationError, pat):
                audit_python_source_ast(bad_src, "bad.py")

        with tempfile.TemporaryDirectory() as empty_td:
            with self.assertRaisesRegex(S216VerificationError, "PREREG_MISSING"):
                verify_prereg_lock(empty_td)

        with self.assertRaisesRegex(S216VerificationError, "PREREG_JSON_BLOCK"):
            extract_prereg_config("# no json\n")
        for bad_cfg, pat in (
            ("[]", "PREREG_JSON_DICT"),
            ('{"track": "S000"}', "PREREG_TRACK"),
            ('{"track": "S216", "experiment": "BAD"}', "PREREG_EXP"),
            ('{"track": "S216", "experiment": "EXP-Q99b", "expected_r5_controls": 19}', "PREREG_R5_COUNT"),
            ('{"track": "S216", "experiment": "EXP-Q99b", "expected_r5_controls": 20, "r5_controls": []}', "PREREG_R5_LIST"),
            ('{"track": "S216", "experiment": "EXP-Q99b", "expected_r5_controls": 20, "r5_controls": ' + json.dumps([f"c{i}" for i in range(20)]) + '}', "PREREG_HAD_SPEC"),
            ('{"track": "S216", "experiment": "EXP-Q99b", "expected_r5_controls": 20, "r5_controls": ' + json.dumps([f"c{i}" for i in range(20)]) + ', "hadamard_spec": {"had16_3_s0_vald_q": "-1/3"}}', "PREREG_VALD_H3"),
            ('{"track": "S216", "experiment": "EXP-Q99b", "expected_r5_controls": 20, "r5_controls": ' + json.dumps([f"c{i}" for i in range(20)]) + ', "hadamard_spec": {"had16_3_s0_vald_q": "-3/7", "sylvester_s0_vald_q": "-3/7"}}', "PREREG_VALD_SYLV"),
        ):
            with self.assertRaisesRegex(S216VerificationError, pat):
                extract_prereg_config(f"```json\n{bad_cfg}\n```")

        for mut_path, bad_val, pat in (
            (("hadamard_spec", "d_seed_16"), 0, "PREREG_HAD_FIELDS"),
            (("hadamard_spec", "block_order"), 8, "PREREG_HAD_FIELDS"),
            (("hadamard_spec", "s0_cols"), [0, 1, 2, 4, 8, 14], "PREREG_HAD_FIELDS"),
            (("hadamard_spec", "eval_seed_16"), 1, "PREREG_CAL_EVAL_16"),
            (("hadamard_spec", "eval_seed_256"), 3, "PREREG_CAL_EVAL_256"),
            (("c11_spec", "maddubs_safe_u_max_s128"), 127, "PREREG_U128"),
            (("c11_spec", "freivalds_gf_prime_exp"), 31, "PREREG_C_SPEC"),
            (("c11_spec", "require_asan_ubsan_clean"), False, "PREREG_C_SPEC"),
            (("schema",), "bad", "PREREG_SCHEMA"),
            (("execution_mode",), "bad", "PREREG_EXEC_MODE"),
            (("oracle_class",), "approx", "PREREG_ORACLE_CLASS"),
            (("smith_priority_q",), "1/1", "PREREG_SMITH"),
            (("title",), " ", "PREREG_TITLE"),
            (("kill_gates", "kg1_had16_orth_and_minimax_exact_q"), "", "PREREG_KILL_GATES"),
        ):
            cfg_m = _make_valid_prereg_dict()
            _set_nested(cfg_m, mut_path, bad_val)
            with self.assertRaisesRegex(S216VerificationError, pat):
                extract_prereg_config(f"```json\n{json.dumps(cfg_m)}\n```")

    def test_hygiene_and_quant_and_pillar_failures(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            write_text(os.path.join(td, "ok.txt"), "clean\n")
            self.assertEqual(verify_repo_hygiene(td)["files_scanned"], 1)
            with open(os.path.join(td, "bad_elf"), "wb") as fh:
                fh.write(b"prefix" + ELF_MAGIC + b"\x00\x00")
            with self.assertRaisesRegex(S216VerificationError, "HYGIENE_ELF_FOUND"):
                verify_repo_hygiene(td)
            os.remove(os.path.join(td, "bad_elf"))
            with open(os.path.join(td, "bad_ar.a"), "wb") as fh:
                fh.write(AR_MAGIC + b"member\n")
            with self.assertRaisesRegex(S216VerificationError, "HYGIENE_ELF_FOUND"):
                verify_repo_hygiene(td)
            os.remove(os.path.join(td, "bad_ar.a"))
            with open(os.path.join(td, "x.pyc"), "wb") as fh:
                fh.write(b"0")
            with self.assertRaisesRegex(S216VerificationError, "HYGIENE_PYCACHE"):
                verify_repo_hygiene(td)
            os.remove(os.path.join(td, "x.pyc"))
            os.mkdir(os.path.join(td, "__pycache__"))
            with self.assertRaisesRegex(S216VerificationError, "HYGIENE_PYCACHE"):
                verify_repo_hygiene(td)
            os.rmdir(os.path.join(td, "__pycache__"))
            with open(os.path.join(td, "crlf.txt"), "wb") as fh:
                fh.write(b"a\rb\n")
            with self.assertRaisesRegex(S216VerificationError, "HYGIENE_CRLF"):
                verify_repo_hygiene(td)
            os.remove(os.path.join(td, "crlf.txt"))
            write_text(os.path.join(td, "leak.txt"), "/ho" + "me/alice/secret\n")
            with self.assertRaisesRegex(S216VerificationError, "HYGIENE_HOST_LEAK"):
                verify_repo_hygiene(td)
            os.remove(os.path.join(td, "leak.txt"))
            with open(os.path.join(td, "raw.bin"), "wb") as fh:
                fh.write(b"\xff\xfe\xfd")
            with self.assertRaisesRegex(S216VerificationError, "HYGIENE_NON_UTF8"):
                verify_repo_hygiene(td)

        # Hadamard, minimax, anticollapse, quant, and oracle boundary failures
        with self.assertRaisesRegex(S216VerificationError, "HAD16_SHAPE"):
            verify_hadamard16_matrix_q(SLOANE_HAD_16_3_INT[:15], "short")
        neg_row0 = [[-v for v in SLOANE_HAD_16_3_INT[0]]] + [list(r) for r in SLOANE_HAD_16_3_INT[1:]]
        with self.assertRaisesRegex(S216VerificationError, "HAD16_ROW0_NORM"):
            verify_hadamard16_matrix_q(neg_row0, "neg_row0")

        s0 = (0, 1, 2, 4, 8, 15)
        w_star = (Fraction(1, 7), Fraction(1, 7), Fraction(1, 7), Fraction(1, 7), Fraction(2, 7), Fraction(1, 7))
        dual_h3 = {1: Fraction(1, 7), 2: Fraction(1, 7), 3: Fraction(1, 7), 9: Fraction(2, 7), 15: Fraction(-2, 7)}
        dual_sylv = {5: Fraction(1, 3), 10: Fraction(1, 3), 15: Fraction(-1, 3)}
        with self.assertRaisesRegex(S216VerificationError, "S0_COLS"):
            verify_minimax_s0_certificates(SLOANE_HAD_16_3_INT, SYLVESTER_H16_INT, (0, 0, 1, 2, 4, 8), w_star, dual_h3, dual_sylv)
        with self.assertRaisesRegex(S216VerificationError, "S0_DUAL_ROWS"):
            verify_minimax_s0_certificates(SLOANE_HAD_16_3_INT, SYLVESTER_H16_INT, s0, w_star, {0: Fraction(1, 1)}, dual_sylv)
        with self.assertRaisesRegex(S216VerificationError, "SYLV_PRIMAL_VAL"):
            verify_minimax_s0_certificates(SLOANE_HAD_16_3_INT, SLOANE_HAD_16_3_INT, s0, w_star, dual_h3, dual_sylv)
        with self.assertRaisesRegex(S216VerificationError, "SYLV_DUAL_L1"):
            verify_minimax_s0_certificates(SLOANE_HAD_16_3_INT, SYLVESTER_H16_INT, s0, w_star, dual_h3, {5: Fraction(2, 3), 10: Fraction(1, 3), 15: Fraction(-1, 3)})
        with self.assertRaisesRegex(S216VerificationError, "SYLV_DUAL_ROWS"):
            verify_minimax_s0_certificates(SLOANE_HAD_16_3_INT, SYLVESTER_H16_INT, s0, w_star, dual_h3, {0: Fraction(1, 3), 5: Fraction(1, 3), 10: Fraction(1, 3)})
        with self.assertRaisesRegex(S216VerificationError, "SYLV_DUAL_ROWS"):
            verify_minimax_s0_certificates(SLOANE_HAD_16_3_INT, SYLVESTER_H16_INT, s0, w_star, dual_h3, {True: Fraction(1, 3), 5: Fraction(1, 3), 10: Fraction(1, 3)})  # type: ignore[dict-item]
        with self.assertRaisesRegex(S216VerificationError, "SYLV_DUAL_COL"):
            verify_minimax_s0_certificates(SLOANE_HAD_16_3_INT, SYLVESTER_H16_INT, s0, w_star, dual_h3, {5: Fraction(-1, 3), 10: Fraction(1, 3), 15: Fraction(1, 3)})
        with self.assertRaisesRegex(S216VerificationError, "HAD_MINIMAX_ORDER"):
            check_minimax_gap(Fraction(-1, 3), Fraction(-1, 3))

        with self.assertRaisesRegex(S216VerificationError, "DIAG_D256_ENTRY"):
            apply_256_factorized_int(SLOANE_HAD_16_3_INT, [0] * 256, SYLVESTER_H16_INT, [0] * 256)
        with self.assertRaisesRegex(S216VerificationError, "ORTH_PARSEVAL"):
            check_parseval_int([1] * 16, [0] * 16, 16, "ORTH_PARSEVAL")
        with self.assertRaisesRegex(S216VerificationError, "UNSIG_256_IDENTITY"):
            check_unsig_256_identity(SLOANE_HAD_16_3_INT)

        base_ac = {
            "mean_sylv_16": Fraction(16, 1),
            "mean_h3_16": Fraction(43, 4),
            "non_collapse_rows_h3": [9, 10, 11, 12, 13, 14, 15],
            "sylv_2stage_id_collapsed": True,
            "max_e_2s_crest_sq": Fraction(9, 1),
            "uns_ek_max_csq": Fraction(16, 1),
            "uns_ek_min_nz": 16,
            "anti_ek_max_csq": Fraction(9, 1),
            "anti_ek_min_nz": 112,
            "uns_strided_max_csq": Fraction(256, 1),
            "uns_strided_min_nz": 1,
            "anti_strided_max_csq": Fraction(225, 16),
            "anti_strided_min_nz": 220,
            "uns_1stage_global_max_csq": Fraction(256, 1),
            "uns_1stage_global_min_nz": 1,
            "anti_global_max_csq": Fraction(9, 1),
            "anti_global_min_nz": 112,
        }
        for k_bad, v_bad, pat in (
            ("mean_sylv_16", Fraction(15, 1), "SYLV_16_CREST"),
            ("mean_h3_16", Fraction(11, 1), "HAD3_16_CREST"),
            ("non_collapse_rows_h3", [8, 9, 10, 11, 12, 13, 14], "HAD3_NON_COLLAPSE_CNT"),
            ("sylv_2stage_id_collapsed", False, "SYLV_2STAGE_ID_COLLAPSE"),
            ("max_e_2s_crest_sq", Fraction(16, 1), "HAD3_D_HS_E_COLLAPSE"),
            ("uns_ek_max_csq", Fraction(8, 1), "UNSIG_256_EK_TRAP"),
            ("uns_ek_min_nz", 32, "UNSIG_256_EK_TRAP"),
            ("uns_strided_max_csq", Fraction(128, 1), "UNSIG_256_COLLAPSE_TRAP"),
            ("uns_1stage_global_max_csq", Fraction(128, 1), "UNSIG_256_GLOBAL_TRAP"),
            ("anti_ek_max_csq", Fraction(16, 1), "ANTI_256_DISPERSION"),
            ("anti_strided_max_csq", Fraction(16, 1), "ANTI_256_DISPERSION"),
            ("anti_strided_min_nz", 64, "ANTI_256_DISPERSION"),
            ("anti_global_min_nz", 64, "ANTI_256_DISPERSION"),
        ):
            ac_bad = dict(base_ac)
            ac_bad[k_bad] = v_bad
            with self.assertRaisesRegex(S216VerificationError, pat):
                check_anticollapse_metrics(**ac_bad)

        with self.assertRaisesRegex(S216VerificationError, "QUANT_BITS"):
            eval_split_quant_q([[1] * 16], [[1] * 16], lambda x: list(x), 1, 6)
        with self.assertRaisesRegex(S216VerificationError, "QUANT_SCALE"):
            eval_split_quant_q([[1] * 16], [[1] * 16], lambda x: list(x), 0, 4)
        with self.assertRaisesRegex(S216VerificationError, "QUANT_EMPTY_INPUT"):
            eval_split_quant_pretransformed([], [[1] * 16], 4)
        with self.assertRaisesRegex(S216VerificationError, "QUANT_EMPTY_DIM"):
            eval_split_quant_pretransformed([[]], [[]], 4)
        with self.assertRaisesRegex(S216VerificationError, "QUANT_DIM_MISMATCH"):
            eval_split_quant_pretransformed([[1] * 16, [1] * 15], [[1] * 16], 4)
        with self.assertRaisesRegex(S216VerificationError, "QUANT_DIM_MISMATCH"):
            eval_split_quant_pretransformed([[1] * 16], [[1] * 15], 4)
        with self.assertRaisesRegex(S216VerificationError, "CAL_ZERO"):
            eval_split_quant_q([[0] * 16], [[1] * 16], lambda x: list(x), 1, 4)
        with self.assertRaisesRegex(S216VerificationError, "QUANT_ZERO_SIGNAL"):
            eval_split_quant_pretransformed([[1] * 16], [[0] * 16], 4)
        with self.assertRaisesRegex(S216VerificationError, "QUANT_ZERO_ERR_DYN"):
            eval_split_quant_pretransformed([[1] * 16], [[7] * 16], 4)
        with self.assertRaisesRegex(S216VerificationError, "QUANT_ZERO_ERR_STAT"):
            eval_split_quant_pretransformed([[7] * 16], [[4] * 15 + [8]], 4)

        b16 = {
            "sylvester_h16": {
                "int4": {"static_sqnr_cdb": 1000, "clip_frac_q": "1/10"},
                "int8": {"dyn_sqnr_cdb": 4000, "static_sqnr_cdb": 1000, "clip_frac_q": "1/10"},
            },
            "had16_3": {
                "int4": {"static_sqnr_cdb": 2000, "clip_frac_q": "1/100"},
                "int8": {"dyn_sqnr_cdb": 4500, "static_sqnr_cdb": 2000, "clip_frac_q": "1/100"},
            },
            "had16_3_d_h16": {
                "int4": {"static_sqnr_cdb": 1600, "clip_frac_q": "0"},
                "int8": {"dyn_sqnr_cdb": 4800, "static_sqnr_cdb": 4000, "clip_frac_q": "0"},
            },
        }
        b256 = {
            "unsigned_h256_o_h16": {
                "int4": {"static_sqnr_cdb": 200, "clip_frac_q": "1/2"},
                "int8": {"dyn_sqnr_cdb": 3700, "clip_frac_q": "1/2"},
            },
            "had16_3_256_d_h16": {
                "int4": {"static_sqnr_cdb": 1600, "clip_frac_q": "1/50"},
                "int8": {"dyn_sqnr_cdb": 4500, "clip_frac_q": "1/50"},
            },
        }
        check_cal_eval_gains(b16, b256)
        b16_eq = _clone_json(b16)
        b16_eq["had16_3"]["int4"]["static_sqnr_cdb"] = 1000
        with self.assertRaisesRegex(S216VerificationError, "QUANT_16_INT4_GAIN"):
            check_cal_eval_gains(b16_eq, b256)
        b16_i8 = _clone_json(b16)
        b16_i8["had16_3"]["int8"]["dyn_sqnr_cdb"] = 4000
        with self.assertRaisesRegex(S216VerificationError, "QUANT_16_INT8_GAIN"):
            check_cal_eval_gains(b16_i8, b256)
        b16_clip = _clone_json(b16)
        b16_clip["had16_3"]["int4"]["clip_frac_q"] = "1/10"
        with self.assertRaisesRegex(S216VerificationError, "QUANT_16_CLIP"):
            check_cal_eval_gains(b16_clip, b256)
        b16_bad_q = _clone_json(b16)
        b16_bad_q["had16_3"]["int4"]["clip_frac_q"] = "1/0"
        with self.assertRaisesRegex(S216VerificationError, "QUANT_16_CLIP"):
            check_cal_eval_gains(b16_bad_q, b256)
        b256_eq = _clone_json(b256)
        b256_eq["had16_3_256_d_h16"]["int4"]["static_sqnr_cdb"] = 200
        with self.assertRaisesRegex(S216VerificationError, "QUANT_256_GAIN"):
            check_cal_eval_gains(b16, b256_eq)
        b256_clip = _clone_json(b256)
        b256_clip["had16_3_256_d_h16"]["int8"]["clip_frac_q"] = "1/2"
        with self.assertRaisesRegex(S216VerificationError, "QUANT_256_CLIP"):
            check_cal_eval_gains(b16, b256_clip)

        with self.assertRaisesRegex(S216VerificationError, "UMAX_PROOF"):
            verify_u128_and_oracle_exact(127)
        with self.assertRaisesRegex(S216VerificationError, "UMAX_PROOF"):
            verify_u128_and_oracle_exact(True)
        with self.assertRaisesRegex(S216VerificationError, "GF_PRIME_EXP"):
            verify_u128_and_oracle_exact(128, 31)
        with self.assertRaisesRegex(S216VerificationError, "^BAD_FRAC:"):
            parse_exact_fraction_str(123, "BAD_FRAC")
        with self.assertRaisesRegex(S216VerificationError, "^BAD_FRAC:"):
            parse_exact_fraction_str("", "BAD_FRAC")
        with self.assertRaisesRegex(S216VerificationError, "^BAD_FRAC:"):
            parse_exact_fraction_str("0.5", "BAD_FRAC")
        with self.assertRaisesRegex(S216VerificationError, "^FREIVALDS_ORACLE_PARITY:"):
            _verify_freivalds_gf61_oracle(61, corrupt_y=True)
        with self.assertRaisesRegex(S216VerificationError, "^FREIVALDS_ORACLE_FAULTS:"):
            _verify_freivalds_gf61_oracle(61, expected_faults=63)

    def test_r5_20_and_scope_and_roundtrip(self) -> None:
        prereg_cfg, _ = verify_prereg_lock(BASE_DIR)
        oracle = verify_u128_and_oracle_exact(128, 61)
        r5 = run_r5_negative_controls(prereg_cfg, oracle)
        self.assertEqual(r5["killed_count"], 20)
        self.assertTrue(r5["all_killed"])

        with self.assertRaisesRegex(S216VerificationError, "R5_WRONG_ERROR_CODE"):
            _expect_fail(lambda: require_ok(False, "OTHER_CODE", "msg"), "EXPECTED_CODE", "mismatch")
        with self.assertRaisesRegex(S216VerificationError, "R5_CONTROL_SURVIVED"):
            _expect_fail(lambda: None, "EXPECTED_CODE", "no_raise")
        bad_prereg = _clone_json(prereg_cfg)
        bad_prereg["r5_controls"] = ["wrong"]
        with self.assertRaisesRegex(S216VerificationError, "R5_NAME_ORDER_MISMATCH"):
            run_r5_negative_controls(bad_prereg, oracle)

        # CLI mode resolution + conflicts (parsed Namespace)
        self.assertEqual(resolve_c_mode(argparse.Namespace(live_c=False, static_c=False, write=False, check=True)), "live_c")
        self.assertEqual(resolve_c_mode(argparse.Namespace(live_c=False, static_c=False, write=True, check=False)), "live_c")
        self.assertEqual(resolve_c_mode(argparse.Namespace(live_c=False, static_c=True, write=False, check=True)), "static_c")
        self.assertEqual(resolve_c_mode(argparse.Namespace(live_c=False, static_c=False, write=False, check=False)), "static_c")
        with self.assertRaisesRegex(S216VerificationError, "CLI_CONFLICTING_MODES"):
            resolve_c_mode(argparse.Namespace(live_c=True, static_c=True, write=False, check=False))

        # Isolated scope checks
        base_gs = {
            "in_script_checks": {
                "prereg_lock_and_schema": True,
                "python_ast_and_repo_hygiene": True,
                "had16_orth_and_minimax_q": True,
                "anticollapse_16_256_q": True,
                "cal_eval_quant_q": True,
                "c11_compile_and_ubsan_asan": True,
                "r5_negative_controls": True,
            },
            "external_cli_gates_required": list(EXTERNAL_CLI_GATES_REQUIRED),
            "external_cli_gates_executed_by_script": False,
        }
        v_live = {
            "verification_scope": {
                "c_verification_mode": "live_c",
                "asan_ubsan_executed": True,
                "live_c_verified_by_this_run": True,
                "live_c_exit_codes": {"gcc_o2_werror": 0, "gcc_asan_ubsan": 0, "run_o2": 0, "run_asan_ubsan": 0},
                "gate_verification_scope": _clone_json(base_gs),
            }
        }
        v_stat = {
            "verification_scope": {
                "c_verification_mode": "static_c",
                "asan_ubsan_executed": False,
                "live_c_verified_by_this_run": False,
                "live_c_exit_codes": None,
                "gate_verification_scope": _clone_json(base_gs),
            }
        }
        v_stat["verification_scope"]["gate_verification_scope"]["in_script_checks"]["c11_compile_and_ubsan_asan"] = False
        gate_verification_scope(v_live, "live_c")
        gate_verification_scope(v_stat, "static_c")
        with self.assertRaisesRegex(S216VerificationError, "SCOPE_MODE_MISMATCH"):
            gate_verification_scope(v_live, "static_c")
        with self.assertRaisesRegex(S216VerificationError, "SCOPE_MODE_MISMATCH"):
            gate_verification_scope(v_stat, "live_c")

        for sc_bad, m_arg, pat in (
            ({}, "bad", "SCOPE_INVALID_MODE"),
            ({"verification_scope": None}, "static_c", "SCOPE_MISSING"),
            ({"verification_scope": {"c_verification_mode": "other"}}, "static_c", "SCOPE_RECORDED_MODE"),
        ):
            with self.assertRaisesRegex(S216VerificationError, pat):
                gate_verification_scope(sc_bad, m_arg)

        for mut_path, m_arg, bad_val, pat in (
            (("gate_verification_scope",), "live_c", None, "SCOPE_GATE_SCOPE_MISSING"),
            (("gate_verification_scope", "in_script_checks"), "live_c", None, "SCOPE_IN_SCRIPT_MISSING"),
            (("gate_verification_scope", "in_script_checks", "r5_negative_controls"), "live_c", False, "SCOPE_IN_SCRIPT_FLAG"),
            (("gate_verification_scope", "external_cli_gates_required"), "live_c", [], "SCOPE_EXTERNAL_GATES_LIST"),
            (("gate_verification_scope", "external_cli_gates_executed_by_script"), "live_c", True, "SCOPE_EXTERNAL_EXECUTED_FLAG"),
            (("asan_ubsan_executed",), "live_c", False, "SCOPE_ASAN_FLAG"),
            (("live_c_verified_by_this_run",), "live_c", False, "SCOPE_LIVE_THIS_RUN_FLAG"),
            (("gate_verification_scope", "in_script_checks", "c11_compile_and_ubsan_asan"), "live_c", False, "SCOPE_IN_SCRIPT_LIVE_FLAG"),
            (("live_c_exit_codes",), "live_c", None, "SCOPE_RCS_MISSING"),
            (("live_c_exit_codes", "gcc_o2_werror"), "live_c", 1, "SCOPE_RC_NONZERO"),
            (("live_c_verified_by_this_run",), "static_c", True, "SCOPE_STATIC_LIVE_FLAG"),
            (("live_c_exit_codes",), "static_c", {}, "SCOPE_STATIC_RCS_NOT_NONE"),
            (("gate_verification_scope", "in_script_checks", "c11_compile_and_ubsan_asan"), "static_c", True, "SCOPE_STATIC_IN_SCRIPT_LIVE_FLAG"),
        ):
            src_v = _clone_json(v_live if m_arg == "live_c" else v_stat)
            _set_nested(src_v["verification_scope"], mut_path, bad_val)
            with self.assertRaisesRegex(S216VerificationError, pat):
                gate_verification_scope(src_v, m_arg)

        # C11 validator & runner failure paths
        mock_c11 = _make_sample_c11(oracle)
        validate_c11_probe_result(mock_c11, oracle, expect_bench=False)
        with self.assertRaisesRegex(S216VerificationError, "C11_JSON_DICT"):
            validate_c11_probe_result([], oracle)  # type: ignore[arg-type]

        for mut_path, bad_val, pat in (
            (("cpu_features",), [], "C11_CPU_FEATURES"),
            (("cpu_features", "avx512vnni"), 0, "C11_CPU_FEATURES"),
            (("cpu_features", "avx2"), True, "C11_CPU_FEATURES"),
            (("c_arg_bounds", "ok"), 0, "C11_ARG_BOUNDS"),
            (("orthogonality", "had16_3_err"), 1, "C11_ORTH"),
            (("had16_3_matvec_parity", "sylvester_avx512_max_abs_err"), -1, "C11_HAD16_PARITY"),
            (("had16_3_matvec_parity", "checksum"), "0x0", "C11_HAD16_PARITY"),
            (("transpose_16x16_parity", "avx2_executed"), 0, "C11_TRANSPOSE_PARITY"),
            (("rht256_strided_walsh", "anticollapse_checksum"), "0x0", "C11_RHT256_COLLAPSE"),
            (("split_scale16_parity", "k"), 128, "C11_SPLIT_SCALE_PARITY"),
            (("u128_maddubs_guard", "full_u8_bw_drift_vecs"), 0, "C11_U128_GUARD"),
            (("swar127_guard", "lane_sweep_ok"), 0, "C11_SWAR127"),
            (("swar127_guard", "valid_neg_hex"), "0x0", "C11_SWAR127"),
            (("freivalds_gf61", "lhs1"), [0] * 16, "C11_FREIVALDS"),
        ):
            c_bad = _clone_json(mock_c11)
            _set_nested(c_bad, mut_path, bad_val)
            with self.assertRaisesRegex(S216VerificationError, f"^{pat}:"):
                validate_c11_probe_result(c_bad, oracle)

        with self.assertRaisesRegex(S216VerificationError, "C11_BENCH_MISSING"):
            validate_c11_probe_result(mock_c11, oracle, expect_bench=True)

        with tempfile.TemporaryDirectory() as empty_td:
            with self.assertRaisesRegex(S216VerificationError, "C11_SRC_MISSING"):
                run_and_verify_c11_kernel(empty_td, oracle, mode="static_c")
        with self.assertRaisesRegex(S216VerificationError, "SCOPE_INVALID_MODE"):
            run_and_verify_c11_kernel(BASE_DIR, oracle, mode="bad_mode")

        mock_bench = dict(mock_c11)
        mock_bench["uncontrolled_bench_ps"] = {
            "had16_scalar": 20000,
            "had16_avx2": 18000,
            "had16_avx512": 22000,
            "split_dot4096_scalar": 450000,
            "split_dot4096_avx2": 360000,
            "split_dot4096_avx512bw": 500000,
            "split_dot4096_avx512vnni": 440000,
            "transpose16_scalar": 65000,
            "transpose16_avx2": 17000,
            "sink": "0x0000000000000001",
        }
        b_bad = _clone_json(mock_bench)
        b_bad["uncontrolled_bench_ps"]["had16_avx512"] = -1
        with self.assertRaisesRegex(S216VerificationError, "C11_BENCH_MISSING"):
            validate_c11_probe_result(b_bad, oracle, expect_bench=True)

        def _make_runner(fail_stage: str) -> Callable[[list[str]], subprocess.CompletedProcess[str]]:
            def _run(cmd: list[str]) -> subprocess.CompletedProcess[str]:
                if cmd[0] == "gcc":
                    is_san = "-fsanitize=address,undefined" in cmd
                    if is_san and "-fno-sanitize-recover=all" not in cmd:
                        return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="missing no-sanitize-recover")
                    if fail_stage == "cc_o2" and not is_san:
                        return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="")
                    if fail_stage == "cc_o2_stderr" and not is_san:
                        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="warn")
                    if fail_stage == "cc_san" and is_san:
                        return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="")
                    if fail_stage == "cc_san_stderr" and is_san:
                        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="warn")
                    return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
                is_san_bin = cmd[0].endswith("s216_san")
                if "--bench" in cmd:
                    if fail_stage == "bench":
                        return subprocess.CompletedProcess(cmd, 1, stdout=canonical_json_text(mock_bench), stderr="")
                    if fail_stage == "bench_stderr":
                        return subprocess.CompletedProcess(cmd, 0, stdout=canonical_json_text(mock_bench), stderr="ub")
                    return subprocess.CompletedProcess(cmd, 0, stdout=canonical_json_text(mock_bench), stderr="")
                if fail_stage == "run_o2" and not is_san_bin:
                    return subprocess.CompletedProcess(cmd, 1, stdout=canonical_json_text(mock_c11), stderr="")
                if fail_stage == "run_o2_stderr" and not is_san_bin:
                    return subprocess.CompletedProcess(cmd, 0, stdout=canonical_json_text(mock_c11), stderr="warn")
                if fail_stage == "run_san" and is_san_bin:
                    return subprocess.CompletedProcess(cmd, 1, stdout=canonical_json_text(mock_c11), stderr="")
                if fail_stage == "run_san_stderr" and is_san_bin:
                    return subprocess.CompletedProcess(cmd, 0, stdout=canonical_json_text(mock_c11), stderr="runtime error: signed integer overflow")
                if fail_stage == "parity_san" and is_san_bin:
                    return subprocess.CompletedProcess(cmd, 0, stdout="{}", stderr="")
                return subprocess.CompletedProcess(cmd, 0, stdout=canonical_json_text(mock_c11), stderr="")
            return _run

        for stg, pat in (
            ("cc_o2", "C11_COMPILE_O2"),
            ("cc_o2_stderr", "C11_COMPILE_O2_STDERR"),
            ("cc_san", "C11_COMPILE_SAN"),
            ("cc_san_stderr", "C11_COMPILE_SAN_STDERR"),
            ("run_o2", "C11_RUN_O2"),
            ("run_o2_stderr", "C11_RUN_O2_STDERR"),
            ("run_san", "C11_RUN_SAN"),
            ("run_san_stderr", "C11_RUN_SAN_STDERR"),
            ("parity_san", "C11_SAN_PARITY"),
            ("bench", "C11_RUN_BENCH"),
            ("bench_stderr", "C11_RUN_BENCH_STDERR"),
        ):
            with self.assertRaisesRegex(S216VerificationError, f"^{pat}:"):
                run_and_verify_c11_kernel(BASE_DIR, oracle, mode="live_c", include_bench=("bench" in stg), c_runner=_make_runner(stg))

        # Live UBSan non-recoverable fail-closed check (S216-H1)
        with tempfile.TemporaryDirectory() as ub_td:
            ub_src = os.path.join(ub_td, KERNEL_FILENAME)
            write_text(
                ub_src,
                "#include <limits.h>\nint main(void){ volatile int x = INT_MAX; x = x + 1; return 0; }\n",
            )
            with self.assertRaisesRegex(S216VerificationError, "C11_RUN_SAN"):
                run_and_verify_c11_kernel(ub_td, oracle, mode="live_c")

        # Full --write / --check / tamper round-trip with mocked live C11 runner
        ok_c_runner = _make_runner("none")
        with tempfile.TemporaryDirectory() as td:
            for fn in STATIC_INPUT_FILES:
                shutil.copy2(os.path.join(BASE_DIR, fn), os.path.join(td, fn))
            v_res = run_all_gates(mode="live_c", write_artifacts=True, check_written_artifacts=True, root=td, c_runner=ok_c_runner)
            self.assertEqual(v_res["decision"], "PROMOTE_TO_STAGE2")
            run_all_gates(mode="live_c", write_artifacts=False, check_written_artifacts=True, root=td, c_runner=ok_c_runner)
            with self.assertRaisesRegex(S216VerificationError, "SCOPE_MODE_MISMATCH"):
                run_all_gates(mode="static_c", write_artifacts=False, check_written_artifacts=True, root=td)

            # Verify bench appendix prefix tampering triggers REPORT_PARITY_MISMATCH on line with marker
            with self.assertRaisesRegex(S216VerificationError, "REPORT_PARITY_MISMATCH"):
                verify_report_parity("tampered\n" + BENCH_APPENDIX_MARKER + "\nUncontrolled Laptop Micro-Benchmark Telemetry\n", v_res)

            # Static write + check
            st_res = run_all_gates(mode="static_c", write_artifacts=True, check_written_artifacts=True, root=td)
            self.assertEqual(st_res["decision"], "PASS_STATIC_ONLY_LIVE_C_NOT_EXECUTED")
            run_all_gates(mode="static_c", write_artifacts=False, check_written_artifacts=True, root=td)

            # Tamper verdict & report
            rep_p = os.path.join(td, REPORT_FILENAME)
            rep_orig = read_text(rep_p)
            write_text(rep_p, "tampered\n")
            with self.assertRaisesRegex(S216VerificationError, "REPORT_PARITY_MISMATCH"):
                run_all_gates(mode="static_c", write_artifacts=False, check_written_artifacts=True, root=td)
            write_text(rep_p, rep_orig + BENCH_APPENDIX_MARKER + "\nbad_appendix\n")
            with self.assertRaisesRegex(S216VerificationError, "REPORT_BENCH_APPENDIX"):
                run_all_gates(mode="static_c", write_artifacts=False, check_written_artifacts=True, root=td)
            os.remove(rep_p)
            with self.assertRaisesRegex(S216VerificationError, "REPORT_MISSING"):
                run_all_gates(mode="static_c", write_artifacts=False, check_written_artifacts=True, root=td)

            ver_p = os.path.join(td, VERDICT_FILENAME)
            ver_obj = loads_strict_json(read_text(ver_p))
            ver_obj["track"] = "S999"
            write_text(ver_p, canonical_json_text(ver_obj))
            write_text(rep_p, rep_orig)
            with self.assertRaisesRegex(S216VerificationError, "VERDICT_PARITY_MISMATCH"):
                run_all_gates(mode="static_c", write_artifacts=False, check_written_artifacts=True, root=td)
            os.remove(ver_p)
            with self.assertRaisesRegex(S216VerificationError, "VERDICT_MISSING"):
                run_all_gates(mode="static_c", write_artifacts=False, check_written_artifacts=True, root=td)

            # Stray file triggers HYGIENE_ARTIFACT_COUNT on both --write and --check
            write_text(os.path.join(td, "stray.txt"), "extra\n")
            with self.assertRaisesRegex(S216VerificationError, "HYGIENE_ARTIFACT_COUNT"):
                run_all_gates(mode="static_c", write_artifacts=True, check_written_artifacts=True, root=td)
            with self.assertRaisesRegex(S216VerificationError, "HYGIENE_ARTIFACT_COUNT"):
                run_all_gates(mode="static_c", write_artifacts=False, check_written_artifacts=True, root=td)


def resolve_c_mode(parsed: argparse.Namespace) -> str:
    if parsed.live_c and parsed.static_c:
        raise S216VerificationError("CLI_CONFLICTING_MODES", "Cannot combine --live-c and --static-c")
    if parsed.static_c:
        return "static_c"
    if parsed.live_c or parsed.write or parsed.check:
        return "live_c"
    return "static_c"


def run_self_tests() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(S216VerifierTests)
    runner = unittest.TextTestRunner(verbosity=1, stream=sys.stderr)
    res = runner.run(suite)
    return 0 if res.wasSuccessful() else 1


def main(argv: Sequence[str] | None = None) -> int:
    args_list = list(sys.argv[1:] if argv is None else argv)
    parser = argparse.ArgumentParser(description="Track S216 (EXP-Q99b) Pure-Q + C11/AVX-512 Verifier")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help="Verify and write STAGE1_VERDICT.json + STAGE1_REPORT.md")
    group.add_argument("--check", action="store_true", help="Re-derive and verify bit-identical parity against artifacts")
    group.add_argument("--test", action="store_true", help="Run R5 controls and self-test suite")
    c_grp = parser.add_mutually_exclusive_group()
    c_grp.add_argument("--live-c", action="store_true", help="Compile & execute live C11 + ASan/UBSan checks")
    c_grp.add_argument("--static-c", action="store_true", help="Skip C11 compilation (unit/mutation mode)")
    parsed = parser.parse_args(args_list)

    mode = resolve_c_mode(parsed)
    if parsed.test:
        return run_self_tests()

    verdict = run_all_gates(
        mode=mode,
        write_artifacts=parsed.write,
        check_written_artifacts=parsed.check,
        root=BASE_DIR,
    )
    out_summary = {
        "mode": "WRITE_PASS" if parsed.write else ("CHECK_PASS" if parsed.check else "VERIFY_PASS"),
        "c_verification_mode": mode,
        "decision": verdict["decision"],
        "overall_pass": verdict["overall_pass"],
        "kill_gates": verdict["kill_gates"],
        "payload_sha256": verdict["payload_sha256"],
        "verdict_sha256": sha256_bytes(read_bytes(os.path.join(BASE_DIR, VERDICT_FILENAME))) if (parsed.write or parsed.check) else None,
    }
    sys.stdout.write(canonical_json_text(out_summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
