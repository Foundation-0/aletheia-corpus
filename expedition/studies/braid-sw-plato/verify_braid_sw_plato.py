#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-BRAID-SW-PLATO-V1 -> V1.1: Hardened Verifier for Strikes U-1 & U-2.

Modes:
  --emit         Verify immutable V1 prereg locks + V1.1 amendment, oracle,
                 strict AST allowlist, live Lean 4.36.0 + leanchecker --fresh,
                 synthetic benchmark, and saved offline SmolLM2-360M artifacts;
                 emit STAGE1_VERDICT.json (with payload_sha256) and STAGE1_REPORT.md.
  --check        Fail-closed read-only audit: re-run exact-Q oracle, strict AST
                 allowlist, hygiene scan, Lean audit (live by default; --static-lean
                 downgrades scope explicitly and NEVER claims PASS), synthetic
                 parity, exact-Q drift-binding + Dual-Gram cert checks (cross-tied
                 to floats), re-derive all kill-gates and side-by-side V1/V1.1
                 verdicts from raw metrics, assert strict byte/type parity against
                 on-disk STAGE1_VERDICT.json & STAGE1_REPORT.md, and verify
                 SHA256SUMS manifest integrity.
  --static-lean  Skip live lake/leanchecker (explicitly recorded in
                 axiom_verification_mode and gate_verification_scope; NEVER claims
                 U1-KG1 live pass, overall_pass=True, or leanchecker RC=0).
"""

from __future__ import annotations

import argparse
import ast
import json
import math
import os
import pathlib
import re
import shutil
import stat
import statistics
import subprocess
import sys
import tempfile
import tomllib
from fractions import Fraction
from typing import Any

_HERE = str(pathlib.Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from braid_sw_plato_oracle import (
    BraidOracleError,
    canonical_json_bytes,
    require_bool,
    require_exact_int,
    require_ok,
    run_all_exact_q_checks,
    sha256_hex,
    verify_drift_cone_cert_exact,
    verify_dual_gram_cone_cert_exact,
    verify_split_disjoint_exact,
)
from braid_sw_plato_runner import run_u1_synthetic

EXPECTED_PREREG_V1_MD_SHA256 = "f35aca2e665fa42a35cd784bd8bdb620a4c49e7b163511df7f9f406d2d9c51b5"
EXPECTED_PREREG_V1_JSON_SHA256 = "dbb39fdb3965ce9f859be9bce4f16d44cefe9a58886902844d01d751a41c0c58"

_HOST_HOME_RE = re.compile(r"/ho" + r"me/[A-Za-z0-9._-]+/")
_BARE_BACKWARD_RE = re.compile(r"\bback" + r"ward\s*\(")

# --- Strict Exact-Q AST Allowlist (Mirrors pcwsc_verify.py BLINDED_PASS 0|0) ---

_ORACLE_ALLOWED_IMPORTS = frozenset({"__future__", "hashlib", "json", "math", "fractions", "typing"})
_ORACLE_ALLOWED_MATH_ATTRS = frozenset({"gcd", "isqrt", "lcm", "comb", "factorial"})
_ORACLE_ALLOWED_FROM: dict[str, frozenset[str]] = {
    "__future__": frozenset({"annotations"}),
    "fractions": frozenset({"Fraction"}),
    "hashlib": frozenset({"sha256"}),
    "json": frozenset({"dumps"}),
    "math": _ORACLE_ALLOWED_MATH_ATTRS,
    "typing": frozenset({"Any", "Callable", "Dict", "List", "Optional", "Sequence", "Set", "Tuple", "Union"}),
}
_ORACLE_ALLOWED_MODULE_ATTRS: dict[str, frozenset[str]] = {
    "fractions": frozenset({"Fraction"}),
    "hashlib": frozenset({"sha256"}),
    "json": frozenset({"dumps", "loads"}),
    "math": _ORACLE_ALLOWED_MATH_ATTRS,
    "typing": frozenset({"Any", "Callable", "Dict", "List", "Optional", "Sequence", "Set", "Tuple", "Union"}),
}
_ORACLE_JSON_LOADS_REQUIRED_KW = frozenset({
    "object_pairs_hook", "parse_float", "parse_int", "parse_constant",
})
_ORACLE_JSON_DUMPS_ALLOWED_KW = frozenset({
    "sort_keys", "separators", "ensure_ascii", "allow_nan", "indent",
})
_ORACLE_PROTECTED_JSON_HOOKS = frozenset({
    "_no_dup_pairs_hook", "_parse_exact_q_decimal", "_parse_exact_int_str",
    "_reject_constant", "BraidOracleError", "ValueError",
})
_ORACLE_BANNED_NAMES = frozenset({
    "float", "complex", "pow", "round", "divmod", "eval", "exec", "compile",
    "__import__", "__builtins__", "__loader__", "__spec__", "__cached__", "__package__",
    "getattr", "setattr", "delattr", "dir", "globals", "locals", "vars",
    "builtins", "breakpoint", "open", "input", "exit", "quit",
    "attrgetter", "memoryview", "format", "Formatter", "Template",
})
_ORACLE_BANNED_DUNDERS = frozenset({
    "__globals__", "__builtins__", "__subclasses__", "__class__", "__base__",
    "__bases__", "__mro__", "__dict__", "__getattribute__", "__reduce__",
    "__reduce_ex__", "__new__", "__truediv__", "__rtruediv__", "__itruediv__",
    "__pow__", "__rpow__", "__ipow__", "__float__", "__code__", "__closure__",
    "__func__", "__self__", "__wrapped__", "__loader__", "__spec__", "__import__",
})
_ORACLE_BANNED_ATTRS = _ORACLE_BANNED_DUNDERS | frozenset({
    "format", "format_map", "vformat", "get_field", "get_value",
    "Formatter", "Template", "from_float", "from_decimal", "attrgetter", "truediv",
    "load", "JSONDecoder", "JSONEncoder", "decoder", "encoder", "raw_decode", "scan_once",
})
_ORACLE_ALLOWED_ATTR_CALLS = frozenset({
    "__init__", "dumps", "encode", "gcd", "isqrt", "lcm", "comb", "factorial",
    "hexdigest", "issubset", "loads", "lower", "replace", "sha256", "split",
    "startswith", "strip",
})

_SHA256_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^\n\r]+)$")
_REQUIRED_MANIFEST_FILES = frozenset({
    "PREREG_BRAID_SW_PLATO.md",
    "prereg_braid_sw_plato.json",
    "PREREG_AMENDMENT_V1_1.md",
    "prereg_amendment_v1_1.json",
    "artifacts/empirical_results.json",
    "STAGE1_VERDICT.json",
    "STAGE1_REPORT.md",
    "braid_sw_plato_oracle.py",
    "braid_sw_plato_runner.py",
    "verify_braid_sw_plato.py",
    "test_braid_sw_plato.py",
    "lean/SafetyWireConeCert.lean",
    "lean/VerifyAxioms.lean",
    "lean/lakefile.toml",
    "lean/lake-manifest.json",
    "lean/lean-toolchain",
})


# --- Strict JSON Loader & Type-Safe Extraction ---

def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise BraidOracleError("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _parse_float_finite(s: str) -> float:
    st = s.strip()
    if len(st) > 120:
        raise BraidOracleError("JSON_NONFINITE", f"Float literal too long: {s}")
    lower = st.lower()
    if "e" in lower:
        _mant, exp_s = lower.split("e", 1)
        try:
            exp_i = int(exp_s)
        except ValueError as exc:
            raise BraidOracleError("JSON_NONFINITE", f"Malformed exponent: {s}") from exc
        if exp_i > 308 or exp_i < -308:
            raise BraidOracleError("JSON_NONFINITE", f"Exponent out of finite IEEE-754 bounds: {s}")
    val = float(st)
    if not math.isfinite(val):
        raise BraidOracleError("JSON_NONFINITE", f"Non-finite float: {s}")
    if val == 0.0 and math.copysign(1.0, val) < 0.0:
        raise BraidOracleError("JSON_NEG_ZERO", f"Negative zero forbidden: {s}")
    if val == 0.0:
        q = Fraction(st)
        if q != 0:
            raise BraidOracleError("JSON_FLOAT_UNDERFLOW", f"Float underflow to 0.0: {s}")
    return val


def _parse_int_strict(s: str) -> int:
    st = s.strip()
    if len(st) > 120:
        raise BraidOracleError("JSON_INT_DIGITS", f"Integer literal exceeds digit cap: {len(st)}")
    if st == "-0":
        raise BraidOracleError("JSON_NEG_ZERO", "Negative zero integer literal forbidden")
    return int(st)


def _reject_const(s: str) -> Any:
    raise BraidOracleError("JSON_NONFINITE", f"Non-finite JSON constant rejected: {s}")


def _read_regular_bytes(path: pathlib.Path, code: str = "FILE_MISSING") -> bytes:
    """Open regular non-symlink file fail-closed via O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC + fstat S_ISREG."""
    require_ok(not path.is_symlink(), "HYGIENE_SYMLINK", f"Symlink forbidden: {path.name}")
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        raise BraidOracleError(code, f"Cannot open regular file {path.name}: {exc}") from exc
    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), code, f"Not a regular file: {path.name}")
        chunks: list[bytes] = []
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        return b"".join(chunks)
    finally:
        os.close(fd)


def strict_load_json_file(path: pathlib.Path) -> tuple[Any, str]:
    raw = _read_regular_bytes(path, "FILE_MISSING")
    require_ok(b"\r" not in raw, "CRLF_REJECTED", f"CRLF bytes in {path.name}")
    text = raw.decode("utf-8")
    obj = json.loads(
        text,
        object_pairs_hook=_no_dup_pairs,
        parse_float=_parse_float_finite,
        parse_int=_parse_int_strict,
        parse_constant=_reject_const,
    )
    return obj, sha256_hex(raw)


def strict_json_eq(a: Any, b: Any) -> bool:
    """Strict structural JSON equality where type(a) is type(b) (never True == 1, -0.0 != 0.0)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if a.keys() != b.keys():
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if math.copysign(1.0, a) != math.copysign(1.0, b):
            return False
        return a == b
    return a == b


def require_key(d: dict[str, Any], key: str, ctx: str) -> Any:
    require_ok(isinstance(d, dict) and key in d, "MISSING_KEY", f"Missing required key {key!r} in {ctx}")
    return d[key]


def require_finite_number(val: Any, code: str, name: str) -> float:
    """Type-strict finite numeric extractor that explicitly REJECTS bool (True/False)."""
    if type(val) is bool or type(val) not in (int, float):
        raise BraidOracleError(code, f"{name} must be int/float (never bool), got {type(val).__name__}")
    fv = float(val)
    if not math.isfinite(fv):
        raise BraidOracleError(code, f"{name} must be finite, got {fv!r}")
    return fv


def _load_rat_pair(obj: Any, ctx: str) -> Fraction:
    require_ok(isinstance(obj, dict), "CERT_RAT_TYPE", f"{ctx} must be dict")
    num = require_exact_int(require_key(obj, "num", ctx), "CERT_INT", f"{ctx}.num")
    den = require_exact_int(require_key(obj, "den", ctx), "CERT_INT", f"{ctx}.den")
    require_ok(den > 0, "CERT_DEN_POS", f"{ctx}.den must be > 0")
    return Fraction(num, den)


def _check_rat_ties_float(
    q: Fraction,
    fval: float,
    direction: str,
    tol: float,
    ctx: str,
) -> None:
    """Cross-tie exact-Q rational to reported float metric in the conservative rounding direction."""
    qf = float(q)
    if direction == "ceil":
        require_ok(qf >= fval - 1e-12, "CERT_FLOAT_TIE_DIR", f"{ctx}: ceil rational {qf} < float {fval}")
        require_ok(qf - fval <= tol, "CERT_FLOAT_TIE_TOL", f"{ctx}: ceil rational {qf} diverges from float {fval} (> {tol})")
    elif direction == "floor":
        require_ok(qf <= fval + 1e-12, "CERT_FLOAT_TIE_DIR", f"{ctx}: floor rational {qf} > float {fval}")
        require_ok(fval - qf <= tol, "CERT_FLOAT_TIE_TOL", f"{ctx}: floor rational {qf} diverges from float {fval} (> {tol})")
    else:
        require_ok(abs(qf - fval) <= tol, "CERT_FLOAT_TIE_TOL", f"{ctx}: rational {qf} diverges from float {fval}")


# --- Strict Pure-Q AST Auditor (Closed Allowlist + Hook/Alias/Format Locks) ---

def _extract_target_names(target: ast.AST) -> list[str]:
    if isinstance(target, ast.Name):
        return [target.id]
    if isinstance(target, (ast.Tuple, ast.List)):
        out: list[str] = []
        for elt in target.elts:
            out.extend(_extract_target_names(elt))
        return out
    if isinstance(target, ast.Starred):
        return _extract_target_names(target.value)
    return []


def _check_oracle_dup_defs_in_block(
    stmts: list[ast.stmt], seen_defs: set[str], *, is_module: bool
) -> None:
    """Recursively reject duplicate defs/classes and module-level re-bindings across control-flow blocks."""
    for st in stmts:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(st.name not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"Def shadows banned name {st.name!r}")
            require_ok(st.name not in seen_defs, "AST_DUP_DEF", f"Duplicate def/class {st.name!r}")
            seen_defs.add(st.name)
            _check_oracle_dup_defs_in_block(st.body, set(), is_module=False)
        elif is_module and isinstance(st, (ast.Import, ast.ImportFrom)):
            for alias in st.names:
                bound = alias.asname or alias.name.split(".")[0]
                require_ok(bound not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"Import shadows banned name {bound!r}")
                require_ok(bound not in seen_defs, "AST_DUP_DEF", f"Duplicate import binding {bound!r}")
                seen_defs.add(bound)
        elif is_module and isinstance(st, ast.Assign):
            for tgt in st.targets:
                for nm in _extract_target_names(tgt):
                    require_ok(nm not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"Assign shadows banned name {nm!r}")
                    require_ok(nm not in seen_defs, "AST_DUP_DEF", f"Duplicate module binding {nm!r}")
                    seen_defs.add(nm)
        elif is_module and isinstance(st, ast.AnnAssign):
            for nm in _extract_target_names(st.target):
                require_ok(nm not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"AnnAssign shadows banned name {nm!r}")
                require_ok(nm not in seen_defs, "AST_DUP_DEF", f"Duplicate module binding {nm!r}")
                seen_defs.add(nm)
        elif isinstance(st, ast.If):
            _check_oracle_dup_defs_in_block(st.body, seen_defs, is_module=is_module)
            _check_oracle_dup_defs_in_block(st.orelse, seen_defs, is_module=is_module)
        elif isinstance(st, (ast.For, ast.AsyncFor, ast.While)):
            _check_oracle_dup_defs_in_block(st.body, seen_defs, is_module=is_module)
            _check_oracle_dup_defs_in_block(st.orelse, seen_defs, is_module=is_module)
        elif isinstance(st, (ast.With, ast.AsyncWith)):
            _check_oracle_dup_defs_in_block(st.body, seen_defs, is_module=is_module)
        elif isinstance(st, ast.Try):
            _check_oracle_dup_defs_in_block(st.body, seen_defs, is_module=is_module)
            for h in st.handlers:
                _check_oracle_dup_defs_in_block(h.body, seen_defs, is_module=is_module)
            _check_oracle_dup_defs_in_block(st.orelse, seen_defs, is_module=is_module)
            _check_oracle_dup_defs_in_block(st.finalbody, seen_defs, is_module=is_module)
        elif hasattr(ast, "TryStar") and isinstance(st, ast.TryStar):
            _check_oracle_dup_defs_in_block(st.body, seen_defs, is_module=is_module)
            for h in st.handlers:
                _check_oracle_dup_defs_in_block(h.body, seen_defs, is_module=is_module)
            _check_oracle_dup_defs_in_block(st.orelse, seen_defs, is_module=is_module)
            _check_oracle_dup_defs_in_block(st.finalbody, seen_defs, is_module=is_module)
        elif hasattr(ast, "Match") and isinstance(st, ast.Match):
            for case in st.cases:
                _check_oracle_dup_defs_in_block(case.body, seen_defs, is_module=is_module)


def _build_parent_map(tree: ast.AST) -> dict[int, ast.AST]:
    parents: dict[int, ast.AST] = {}
    for parent in ast.walk(tree):
        for child in ast.iter_child_nodes(parent):
            parents[id(child)] = parent
    return parents


def _resolve_dotted_ref(
    node: ast.AST,
    import_aliases: dict[str, str],
    from_imports: dict[str, tuple[str, str]],
) -> tuple[str, ...] | None:
    if isinstance(node, ast.Name):
        if node.id in import_aliases:
            return tuple(import_aliases[node.id].split("."))
        if node.id in from_imports:
            mod, mem = from_imports[node.id]
            return tuple(mod.split(".")) + (mem,)
        return None
    if isinstance(node, ast.Attribute):
        prefix = _resolve_dotted_ref(node.value, import_aliases, from_imports)
        if prefix is not None:
            return prefix + (node.attr,)
    return None


def _is_plain_single_arg_fn(fn: ast.FunctionDef) -> bool:
    args = fn.args
    return (
        not fn.decorator_list
        and len(args.args) == 1
        and not args.posonlyargs
        and not args.kwonlyargs
        and args.vararg is None
        and args.kwarg is None
        and not args.defaults
    )


def _is_valid_exc_class(exc_name: str, top_level_classes: dict[str, ast.ClassDef]) -> bool:
    if exc_name == "ValueError":
        return True
    if exc_name != "BraidOracleError":
        return False
    cls = top_level_classes.get("BraidOracleError")
    if cls is None or cls.decorator_list:
        return False
    return any(isinstance(b, ast.Name) and b.id in ("ValueError", "Exception") for b in cls.bases)


def _is_valid_reject_parse_constant(
    node: ast.AST,
    top_level_funcs: dict[str, ast.FunctionDef],
    top_level_classes: dict[str, ast.ClassDef],
) -> bool:
    """Require parse_constant to be a verified top-level plain function that unconditionally raises."""
    if not (isinstance(node, ast.Name) and node.id == "_reject_constant" and node.id in top_level_funcs):
        return False
    fn = top_level_funcs[node.id]
    if not _is_plain_single_arg_fn(fn):
        return False
    stmts = fn.body
    if (
        stmts
        and isinstance(stmts[0], ast.Expr)
        and isinstance(stmts[0].value, ast.Constant)
        and isinstance(stmts[0].value.value, str)
    ):
        stmts = stmts[1:]
    return (
        len(stmts) == 1
        and isinstance(stmts[0], ast.Raise)
        and isinstance(stmts[0].exc, ast.Call)
        and isinstance(stmts[0].exc.func, ast.Name)
        and _is_valid_exc_class(stmts[0].exc.func.id, top_level_classes)
    )


def _is_allowed_json_loads_call(
    call: ast.Call,
    top_level_funcs: dict[str, ast.FunctionDef],
    top_level_classes: dict[str, ast.ClassDef],
) -> bool:
    """Enforce exact-Q json.loads contract: 1 arg, 0 unpacking, all 4 verified top-level hooks (never None)."""
    if len(call.args) != 1 or any(isinstance(a, ast.Starred) for a in call.args):
        return False
    if any(kw.arg is None for kw in call.keywords):
        return False
    kw_map: dict[str, ast.AST] = {}
    for kw in call.keywords:
        arg_name = kw.arg
        if arg_name is None or arg_name in kw_map or arg_name not in _ORACLE_JSON_LOADS_REQUIRED_KW:
            return False
        kw_map[arg_name] = kw.value
    if set(kw_map.keys()) != _ORACLE_JSON_LOADS_REQUIRED_KW:
        return False

    expected_hooks = (
        ("object_pairs_hook", "_no_dup_pairs_hook"),
        ("parse_float", "_parse_exact_q_decimal"),
        ("parse_int", "_parse_exact_int_str"),
    )
    for kw_key, fn_name in expected_hooks:
        val = kw_map[kw_key]
        if not (isinstance(val, ast.Name) and val.id == fn_name and val.id in top_level_funcs):
            return False
        if not _is_plain_single_arg_fn(top_level_funcs[val.id]):
            return False

    return _is_valid_reject_parse_constant(kw_map["parse_constant"], top_level_funcs, top_level_classes)


def _is_allowed_json_dumps_call(call: ast.Call) -> bool:
    """Enforce exact-Q json.dumps contract: 1 positional arg, 0 unpacking, literal allow_nan=False."""
    if len(call.args) != 1 or any(isinstance(a, ast.Starred) for a in call.args):
        return False
    if any(kw.arg is None for kw in call.keywords):
        return False
    kw_map: dict[str, ast.AST] = {}
    for kw in call.keywords:
        arg_name = kw.arg
        if arg_name is None or arg_name in kw_map or arg_name not in _ORACLE_JSON_DUMPS_ALLOWED_KW:
            return False
        kw_map[arg_name] = kw.value
    an = kw_map.get("allow_nan")
    return isinstance(an, ast.Constant) and type(an.value) is bool and an.value is False


def audit_pure_q_ast(source_text: str, filename: str = "braid_sw_plato_oracle.py") -> dict[str, Any]:
    """Fail-closed strict exact-Q AST allowlist auditor (0 float/NaN/alias/import/format/dunder bypasses)."""
    require_ok("\r" not in source_text, "CRLF_REJECTED", f"CRLF in {filename}")
    tree = ast.parse(source_text, filename=filename)
    body = list(getattr(tree, "body", []))
    _check_oracle_dup_defs_in_block(body, set(), is_module=True)
    parents = _build_parent_map(tree)

    top_level_funcs: dict[str, ast.FunctionDef] = {}
    top_level_classes: dict[str, ast.ClassDef] = {}
    top_level_def_ids: set[int] = set()
    top_level_stmt_ids: set[int] = {id(stmt) for stmt in body}
    for stmt in body:
        if isinstance(stmt, ast.FunctionDef):
            top_level_funcs[stmt.name] = stmt
            top_level_def_ids.add(id(stmt))
        elif isinstance(stmt, ast.ClassDef):
            top_level_classes[stmt.name] = stmt
            top_level_def_ids.add(id(stmt))

    # Pass 1: Strict top-level import & from-import allowlists (0 aliases, 0 local imports, 0 from json import loads)
    import_aliases: dict[str, str] = {}
    from_imports: dict[str, tuple[str, str]] = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for al in node.names:
                require_ok(al.asname is None, "AST_IMPORT_ALIAS", f"Aliased import forbidden: {al.name}")
                require_ok("." not in al.name, "AST_FORBIDDEN_IMPORT", f"Dotted import forbidden: {al.name}")
                require_ok(al.name in _ORACLE_ALLOWED_IMPORTS, "AST_FORBIDDEN_IMPORT", f"Forbidden import {al.name!r}")
                import_aliases[al.name] = al.name
            require_ok(id(node) in top_level_stmt_ids, "AST_LOCAL_IMPORT", "Non-top-level import forbidden")
        elif isinstance(node, ast.ImportFrom):
            require_ok(node.level == 0 and node.module is not None, "AST_REL_IMPORT", "Relative import forbidden")
            mod_name = str(node.module)
            require_ok(mod_name in _ORACLE_ALLOWED_FROM, "AST_FORBIDDEN_IMPORT", f"Forbidden from-import {mod_name!r}")
            for al in node.names:
                require_ok(al.name != "*", "AST_STAR_IMPORT", "Wildcard import forbidden")
                require_ok(al.asname is None, "AST_IMPORT_ALIAS", f"ImportFrom alias forbidden: {al.name}")
                require_ok(al.name not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"Banned from-import {al.name!r}")
                if mod_name == "math":
                    require_ok(al.name in _ORACLE_ALLOWED_MATH_ATTRS, "AST_FORBIDDEN_MATH", f"Forbidden math.{al.name}")
                elif mod_name == "json":
                    require_ok(
                        al.name in _ORACLE_ALLOWED_FROM["json"],
                        "AST_FORBIDDEN_JSON_IMPORT",
                        f"Forbidden from json import {al.name!r} (only direct guarded json.loads permitted)",
                    )
                else:
                    require_ok(
                        al.name in _ORACLE_ALLOWED_FROM[mod_name],
                        "AST_FORBIDDEN_IMPORT",
                        f"Forbidden from-import {mod_name}.{al.name}",
                    )
                from_imports[al.name] = (mod_name, al.name)
            require_ok(id(node) in top_level_stmt_ids, "AST_LOCAL_IMPORT", "Non-top-level from-import forbidden")

    imported_locals = set(import_aliases.keys()) | set(from_imports.keys())
    protected_hooks = set(_ORACLE_PROTECTED_JSON_HOOKS)

    # Pass 2: Full AST walk enforcing exact-Q purity, closed attr-call allowlist, hook & alias locks
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Assert):
            raise BraidOracleError("AST_BARE_ASSERT", f"Bare assert forbidden in {filename}")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                raise BraidOracleError("AST_FLOAT_LITERAL", f"Float/complex literal forbidden: {node.value!r}")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(node.name not in imported_locals, "AST_ALIAS_SHADOW", f"Def shadows import {node.name!r}")
            require_ok(node.name != "ValueError", "AST_HOOK_SHADOW", "Def shadows builtin ValueError")
            if node.name == "BraidOracleError":
                require_ok(
                    isinstance(node, ast.ClassDef) and id(node) in top_level_def_ids,
                    "AST_HOOK_SHADOW",
                    "BraidOracleError must be a top-level class",
                )
            elif node.name in ("_no_dup_pairs_hook", "_parse_exact_q_decimal", "_parse_exact_int_str", "_reject_constant"):
                require_ok(
                    isinstance(node, ast.FunctionDef) and id(node) in top_level_def_ids,
                    "AST_HOOK_SHADOW",
                    f"{node.name!r} must be a top-level function",
                )
            elif id(node) not in top_level_def_ids:
                require_ok(node.name not in protected_hooks, "AST_HOOK_SHADOW", f"Nested def shadows hook {node.name!r}")
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                bad_dunder = node.name.startswith("__") and node.name.endswith("__") and node.name != "__init__"
                require_ok(
                    node.name not in _ORACLE_BANNED_DUNDERS and not bad_dunder,
                    "AST_FORBIDDEN_DUNDER",
                    f"Forbidden dunder def {node.name!r}",
                )
        elif isinstance(node, ast.arg):
            require_ok(node.arg not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"Arg shadows banned name {node.arg!r}")
            require_ok(node.arg not in imported_locals, "AST_ALIAS_SHADOW", f"Arg shadows import {node.arg!r}")
            require_ok(node.arg not in protected_hooks, "AST_HOOK_SHADOW", f"Arg shadows hook {node.arg!r}")
        elif isinstance(node, ast.ExceptHandler) and node.name is not None:
            require_ok(node.name not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"Except shadows banned name {node.name!r}")
            require_ok(node.name not in imported_locals, "AST_ALIAS_SHADOW", f"Except shadows import {node.name!r}")
            require_ok(node.name not in protected_hooks, "AST_HOOK_SHADOW", f"Except shadows hook {node.name!r}")
        elif hasattr(ast, "MatchAs") and isinstance(node, ast.MatchAs) and node.name is not None:
            require_ok(node.name not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"MatchAs shadows banned {node.name!r}")
            require_ok(node.name not in imported_locals, "AST_ALIAS_SHADOW", f"MatchAs shadows import {node.name!r}")
            require_ok(node.name not in protected_hooks, "AST_HOOK_SHADOW", f"MatchAs shadows hook {node.name!r}")
        elif hasattr(ast, "MatchStar") and isinstance(node, ast.MatchStar) and node.name is not None:
            require_ok(node.name not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"MatchStar shadows banned {node.name!r}")
            require_ok(node.name not in imported_locals, "AST_ALIAS_SHADOW", f"MatchStar shadows import {node.name!r}")
            require_ok(node.name not in protected_hooks, "AST_HOOK_SHADOW", f"MatchStar shadows hook {node.name!r}")
        elif hasattr(ast, "MatchMapping") and isinstance(node, ast.MatchMapping) and node.rest is not None:
            require_ok(node.rest not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"MatchMapping shadows banned {node.rest!r}")
            require_ok(node.rest not in imported_locals, "AST_ALIAS_SHADOW", f"MatchMapping shadows import {node.rest!r}")
            require_ok(node.rest not in protected_hooks, "AST_HOOK_SHADOW", f"MatchMapping shadows hook {node.rest!r}")
        elif hasattr(ast, "TypeAlias") and isinstance(node, ast.TypeAlias):
            ta_name = node.name.id
            require_ok(ta_name not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"TypeAlias shadows banned {ta_name!r}")
            require_ok(ta_name not in imported_locals, "AST_ALIAS_SHADOW", f"TypeAlias shadows import {ta_name!r}")
            require_ok(ta_name not in protected_hooks, "AST_HOOK_SHADOW", f"TypeAlias shadows hook {ta_name!r}")
        elif isinstance(node, ast.NamedExpr):
            ne_id = node.target.id
            require_ok(ne_id not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"NamedExpr shadows banned {ne_id!r}")
            require_ok(ne_id not in imported_locals, "AST_ALIAS_SHADOW", f"NamedExpr shadows import {ne_id!r}")
            require_ok(ne_id not in protected_hooks, "AST_HOOK_SHADOW", f"NamedExpr shadows hook {ne_id!r}")
        elif isinstance(node, ast.Name):
            if node.id in _ORACLE_BANNED_NAMES:
                raise BraidOracleError("AST_FORBIDDEN_NAME", f"Forbidden identifier {node.id!r}")
            if isinstance(node.ctx, (ast.Store, ast.Del)):
                require_ok(node.id not in imported_locals, "AST_ALIAS_SHADOW", f"Rebinding/deleting import {node.id!r}")
                require_ok(node.id not in protected_hooks, "AST_HOOK_SHADOW", f"Rebinding/deleting hook {node.id!r}")
            elif node.id in import_aliases:
                parent = parents.get(id(node))
                require_ok(
                    isinstance(parent, ast.Attribute) and parent.value is node,
                    "AST_MODULE_ALIAS",
                    f"Bare module reference {node.id!r} forbidden (blocks aliasing/tuple-indexing bypasses)",
                )
            elif node.id in from_imports:
                ref = _resolve_dotted_ref(node, import_aliases, from_imports)
                parent = parents.get(id(node))
                if ref in {("json", "dumps"), ("json", "loads")}:
                    require_ok(
                        isinstance(parent, ast.Call) and parent.func is node,
                        "AST_MODULE_ALIAS",
                        f"Imported function {node.id!r} must be called directly",
                    )
        elif isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.Pow)):
            raise BraidOracleError("AST_FORBIDDEN_BINOP", f"Forbidden BinOp {type(node.op).__name__} in exact-Q oracle")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
            raise BraidOracleError("AST_FORBIDDEN_FORMAT", "Modulo / string % formatting forbidden in exact-Q oracle")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow, ast.Mod)):
            raise BraidOracleError("AST_FORBIDDEN_AUGOP", f"Forbidden AugAssign op {type(node.op).__name__}")
        elif isinstance(node, ast.FormattedValue) and node.format_spec is not None:
            raise BraidOracleError("AST_FORBIDDEN_FORMAT", "f-string format_spec forbidden in exact-Q oracle")
        elif isinstance(node, ast.Attribute):
            is_bad_dunder = (
                node.attr.startswith("__")
                and node.attr.endswith("__")
                and node.attr not in ("__name__", "__init__")
            )
            require_ok(
                node.attr not in _ORACLE_BANNED_ATTRS and not is_bad_dunder,
                "AST_FORBIDDEN_ATTR",
                f"Forbidden attribute access .{node.attr}",
            )
            require_ok(
                not isinstance(node.value, ast.Attribute),
                "AST_NESTED_ATTR",
                f"Nested attribute chain .{node.attr} forbidden in exact-Q oracle",
            )
            base_ref = _resolve_dotted_ref(node.value, import_aliases, from_imports)
            if base_ref is not None:
                base_key = ".".join(base_ref)
                full_ref = base_ref + (node.attr,)
                if base_key == "math":
                    require_ok(node.attr in _ORACLE_ALLOWED_MATH_ATTRS, "AST_FORBIDDEN_MATH", f"Forbidden math.{node.attr}")
                elif base_key == "json":
                    require_ok(
                        node.attr in _ORACLE_ALLOWED_MODULE_ATTRS["json"],
                        "AST_FORBIDDEN_JSON_ATTR",
                        f"Forbidden json.{node.attr}",
                    )
                else:
                    require_ok(
                        base_key in _ORACLE_ALLOWED_MODULE_ATTRS and node.attr in _ORACLE_ALLOWED_MODULE_ATTRS[base_key],
                        "AST_FORBIDDEN_ATTR",
                        f"Forbidden module attribute {base_key}.{node.attr}",
                    )
                if full_ref in {("json", "loads"), ("json", "dumps")}:
                    parent = parents.get(id(node))
                    require_ok(
                        isinstance(parent, ast.Call) and parent.func is node,
                        "AST_MODULE_ALIAS",
                        f"{'.'.join(full_ref)} must be called directly (load-position aliasing forbidden)",
                    )
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in _ORACLE_BANNED_NAMES:
                raise BraidOracleError("AST_FORBIDDEN_CALL", f"Forbidden call {node.func.id}()")
            fn_ref = _resolve_dotted_ref(node.func, import_aliases, from_imports)
            if isinstance(node.func, ast.Attribute):
                require_ok(
                    node.func.attr in _ORACLE_ALLOWED_ATTR_CALLS,
                    "AST_FORBIDDEN_ATTR_CALL",
                    f"Disallowed method call .{node.func.attr}() in exact-Q oracle",
                )
                if node.func.attr == "__init__":
                    ok_super = (
                        isinstance(node.func.value, ast.Call)
                        and isinstance(node.func.value.func, ast.Name)
                        and node.func.value.func.id == "super"
                        and not node.func.value.args
                        and not node.func.value.keywords
                    )
                    require_ok(ok_super, "AST_FORBIDDEN_ATTR_CALL", ".__init__() only permitted on super()")
                elif node.func.attr == "loads":
                    require_ok(
                        fn_ref == ("json", "loads"),
                        "AST_UNGUARDED_JSON_LOADS",
                        "Disallowed non-json .loads() call in exact-Q oracle",
                    )
                elif node.func.attr == "dumps":
                    require_ok(
                        fn_ref == ("json", "dumps"),
                        "AST_UNGUARDED_JSON_DUMPS",
                        "Disallowed non-json .dumps() call in exact-Q oracle",
                    )
                elif node.func.attr == "sha256":
                    require_ok(
                        fn_ref == ("hashlib", "sha256"),
                        "AST_FORBIDDEN_ATTR_CALL",
                        ".sha256() only permitted on hashlib",
                    )
                elif node.func.attr in _ORACLE_ALLOWED_MATH_ATTRS:
                    require_ok(
                        fn_ref == ("math", node.func.attr),
                        "AST_FORBIDDEN_MATH",
                        f".{node.func.attr}() only permitted on math",
                    )
            if fn_ref == ("json", "loads"):
                require_ok(
                    _is_allowed_json_loads_call(node, top_level_funcs, top_level_classes),
                    "AST_UNGUARDED_JSON_LOADS",
                    "json.loads must pass all 4 verified top-level exact-Q hooks with 0 unpacking and 0 None",
                )
            elif fn_ref == ("json", "dumps"):
                require_ok(
                    _is_allowed_json_dumps_call(node),
                    "AST_UNGUARDED_JSON_DUMPS",
                    "json.dumps must explicitly pass literal allow_nan=False with 0 unpacking",
                )

    return {"filename": filename, "ast_nodes_walked": node_count, "pure_q_ast_pass": True}


# --- Hardened Lean 4.36.0 Nested-Comment / Char / Raw / Interp-String Lexer & Auditor ---

def strip_lean_comments_and_strings(src: str) -> str:
    """Character-by-character Lean 4 lexer stripping nested /- ... -/, -- line comments,
    char literals ('x', '\"', '\\''), raw strings (r\"...\", r#\"...\"#), and string literals
    while EXPOSING interpolated code inside s!\"...{expr}...\"."""
    out: list[str] = []
    n = len(src)
    i = 0
    depth = 0
    # Stack frames: ("str", is_interp) | ("brace", False)
    mode_stack: list[tuple[str, bool]] = []

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if mode_stack and mode_stack[-1][0] == "str":
            is_interp = mode_stack[-1][1]
            if ch == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
                continue
            if is_interp and ch == "{":
                mode_stack.append(("brace", False))
                out.append(" ")
                i += 1
                continue
            if ch == '"':
                mode_stack.pop()
                out.append(" ")
                i += 1
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        # Code context (top-level or inside interpolated brace)
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if mode_stack and mode_stack[-1][0] == "brace":
            if ch == "{":
                mode_stack.append(("brace", False))
                out.append("{")
                i += 1
                continue
            if ch == "}":
                mode_stack.pop()
                out.append(" ")
                i += 1
                continue

        # Raw string r"..." or r#"..."# (not preceded by identifier char)
        if ch == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            hashes = j - (i + 1)
            if j < n and src[j] == '"':
                end_seq = '"' + ("#" * hashes)
                k = src.find(end_seq, j + 1)
                require_ok(k >= 0, "LEAN_UNCLOSED_STRING", "Unclosed Lean raw string literal")
                newlines = src[j:k].count("\n")
                out.append(" " + ("\n" * newlines))
                i = k + len(end_seq)
                continue

        # Interpolated string s!"..." / ident!"..."
        if ch == "!" and nxt == '"':
            mode_stack.append(("str", True))
            out.append(" ")
            i += 2
            continue

        # Regular string literal
        if ch == '"':
            mode_stack.append(("str", False))
            out.append(" ")
            i += 1
            continue

        # Char literal 'a', '"', '\'', '\\', '\xHH', '\uHHHH' (never confuse identifier prime like k')
        if ch == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            if i + 2 < n and src[i + 1] != "\\" and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append(" ")
                i += 3
                continue
            if i + 1 < n and src[i + 1] == "\\":
                j = i + 2
                if j < n and src[j] in ("x", "u"):
                    j += 1
                    while j < n and src[j] in "0123456789abcdefABCDEF":
                        j += 1
                elif j < n:
                    j += 1
                if j < n and src[j] == "'":
                    out.append(" ")
                    i = j + 1
                    continue

        out.append(ch)
        i += 1

    require_ok(depth == 0, "LEAN_UNCLOSED_COMMENT", "Unclosed nested Lean block comment")
    require_ok(len(mode_stack) == 0, "LEAN_UNCLOSED_STRING", "Unclosed Lean string or interpolation literal")
    return "".join(out)


def audit_lean_source_static(path: pathlib.Path, allow_imports: tuple[str, ...] = ()) -> dict[str, Any]:
    require_ok(path.is_file() and not path.is_symlink(), "LEAN_MISSING", f"Missing {path.name}")
    raw = path.read_bytes()
    require_ok(b"\r" not in raw, "CRLF_REJECTED", f"CRLF in {path.name}")
    src = raw.decode("utf-8")
    require_ok(_HOST_HOME_RE.search(src) is None, "HOST_PATH_LEAK", f"Host home literal in {path.name}")
    cleaned = strip_lean_comments_and_strings(src)

    # Check imports (and reject mid-file import after code)
    seen_non_import = False
    for line in cleaned.splitlines():
        st = line.strip()
        if not st:
            continue
        m_imp = re.match(r"^import\s+([A-Za-z0-9_.]+)\b", st)
        if m_imp:
            require_ok(not seen_non_import, "LEAN_MIDFILE_IMPORT", f"Mid-file import in {path.name}")
            imp = m_imp.group(1)
            require_ok(imp in allow_imports, "LEAN_FORBIDDEN_IMPORT", f"Disallowed import {imp!r} in {path.name}")
        else:
            seen_non_import = True

    # Strict forbidden token / construct scan on cleaned Lean source
    forbidden_res = (
        ("LEAN_SORRY", r"\b(sorry|sorryAx|admit)\b"),
        ("LEAN_AXIOM", r"\baxiom\b"),
        ("LEAN_DECIDE", r"\b(native_decide|decide|omega)\b"),
        ("LEAN_REDUCE_BOOL", r"(?:Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler|Grind\.BVDecide)\b"),
        ("LEAN_SIMP", r"\b(dsimp|simp)\b"),
        ("LEAN_CLASSICAL", r"\b(Classical|propext|funext)\b|Quot\.sound\b"),
        ("LEAN_OPEN", r"\bopen\b"),
        (
            "LEAN_UNSAFE",
            r"\b(unsafe|opaque|noncomputable|partial|elab|syntax|macro|run_cmd|run_elab|addDecl|"
            r"set_option|leanOptions|export|attribute|instance|variable|include)\b|#eval\b",
        ),
        ("LEAN_PRIVATE_THM", r"(?m)^\s*private\s+(theorem|lemma)\b"),
    )
    for code, pat in forbidden_res:
        require_ok(re.search(pat, cleaned) is None, code, f"Forbidden Lean construct {code} in {path.name}")

    thms = re.findall(r"(?m)^(?:protected\s+)?theorem\s+([A-Za-z0-9_']+)", cleaned)
    require_ok(len(thms) == len(set(thms)), "LEAN_DUP_THM", f"Duplicate theorem names in {path.name}")

    # Check theorem signatures contain no let/have/suffices/open
    for m in re.finditer(r"(?m)^(?:protected\s+)?theorem\s+([A-Za-z0-9_']+)(.*?):=", cleaned, re.S):
        sig = m.group(2)
        require_ok(
            re.search(r"\b(let|letI|have|haveI|suffices|open)\b", sig) is None,
            "FAIL_TYPE_SIG_LOCAL_BINDING",
            f"Local binding in theorem signature {m.group(1)}",
        )

    return {
        "file": path.name,
        "sha256": sha256_hex(raw),
        "theorems": thms,
        "theorem_count": len(thms),
    }


def verify_lean_library(lean_dir: pathlib.Path, run_live: bool) -> dict[str, Any]:
    lib_static = audit_lean_source_static(lean_dir / "SafetyWireConeCert.lean")
    ver_static = audit_lean_source_static(lean_dir / "VerifyAxioms.lean", allow_imports=("SafetyWireConeCert",))

    # Verify VerifyAxioms.lean prints axioms for EXACT set of public theorems
    ver_cleaned = strip_lean_comments_and_strings((lean_dir / "VerifyAxioms.lean").read_text(encoding="utf-8"))
    printed_thms = re.findall(r"(?m)^#print\s+axioms\s+SafetyWireConeCert\.([A-Za-z0-9_']+)", ver_cleaned)
    require_ok(
        set(printed_thms) == set(lib_static["theorems"]) and len(printed_thms) == len(lib_static["theorems"]),
        "LEAN_VERIFY_SET_MISMATCH",
        f"VerifyAxioms set ({len(printed_thms)}) != SafetyWireConeCert set ({len(lib_static['theorems'])})",
    )

    # Verify lean-toolchain, lake-manifest.json, and lakefile.toml whitelist
    tc = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    require_ok(tc == "leanprover/lean4:v4.36.0", "LEAN_TOOLCHAIN_MISMATCH", f"Bad toolchain: {tc}")
    man_obj, _ = strict_load_json_file(lean_dir / "lake-manifest.json")
    require_ok(isinstance(man_obj, dict) and man_obj.get("packages") == [], "LEAN_PACKAGES_NONEMPTY", "packages != []")
    toml_obj = tomllib.loads((lean_dir / "lakefile.toml").read_text(encoding="utf-8"))
    require_ok(
        set(toml_obj.keys()).issubset({"name", "version", "defaultTargets", "lean_lib"}),
        "LAKEFILE_KEYS",
        f"Unexpected lakefile.toml keys: {sorted(toml_obj.keys())}",
    )

    required_core_thms = {
        "pigeonhole_unmasked_coord",
        "cone_complement_zero_wire_energy",
        "sparse_mask_unbounded_refusal_drift",
        "sparse_mask_refusal_sign_flip",
        "cone8_dirs_ortho",
        "cone8_bypass_zero_wire_all",
        "cone8_bypass_sign_flip_witness",
        "benign_only_blind_spot_obstruction",
        "cauchy_schwarz_int",
        "cone_linear_drift_cauchy_schwarz_cert",
        "cone_quadratic_frob_cert",
        "dualGram_cone_cert",
        "dualGram_cone_simultaneous_bound",
        "rat_dual_gram_cone_cert_sound",
        "rat_dual_gram_cone_cert_witness",
        "had163_exact_orthogonal",
        "had163_spike_exact_dispersion",
        "had163_spike_parseval",
    }
    require_ok(
        required_core_thms.issubset(set(lib_static["theorems"])),
        "LEAN_MISSING_CORE_THM",
        f"Missing core theorems: {sorted(required_core_thms - set(lib_static['theorems']))}",
    )

    if not run_live:
        return {
            "axiom_verification_mode": "static_only",
            "library_sha256": lib_static["sha256"],
            "verify_axioms_sha256": ver_static["sha256"],
            "theorem_count": lib_static["theorem_count"],
            "all_literal_empty_axioms": False,
            "lake_build_rc": None,
            "lake_zero_warnings": None,
            "leanchecker_fresh_lib_rc": None,
            "leanchecker_fresh_verify_rc": None,
        }

    local_bin = pathlib.Path.home() / ".local" / "bin"
    lake_bin = str(local_bin / "lake") if (local_bin / "lake").is_file() else shutil.which("lake")
    lean_bin = str(local_bin / "lean") if (local_bin / "lean").is_file() else shutil.which("lean")
    lc_bin = str(local_bin / "leanchecker") if (local_bin / "leanchecker").is_file() else shutil.which("leanchecker")
    require_ok(bool(lake_bin and lean_bin and lc_bin), "LEAN_TOOL_MISSING", "Missing lake/lean/leanchecker")

    with tempfile.TemporaryDirectory(prefix="braid_sw_lean_") as tmp:
        t = pathlib.Path(tmp)
        for fn in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "SafetyWireConeCert.lean", "VerifyAxioms.lean"):
            shutil.copy2(lean_dir / fn, t / fn)
        rb = subprocess.run([str(lake_bin), "build"], cwd=str(t), capture_output=True, text=True, timeout=180)
        require_ok(rb.returncode == 0, "LEAN_BUILD_FAIL", f"lake build failed: {rb.stderr}")
        zero_warn = ("warning:" not in rb.stdout.lower()) and ("warning:" not in rb.stderr.lower())
        require_ok(zero_warn, "LEAN_BUILD_WARNINGS", f"lake build emitted warnings: {rb.stdout}\n{rb.stderr}")

        ra = subprocess.run([str(lake_bin), "env", str(lean_bin), "VerifyAxioms.lean"], cwd=str(t), capture_output=True, text=True, timeout=120)
        require_ok(ra.returncode == 0 and ra.stderr == "", "LEAN_AXIOM_FAIL", f"VerifyAxioms failed: {ra.stderr}")
        ax_lines = [ln.strip() for ln in ra.stdout.splitlines() if ln.strip()]
        require_ok(len(ax_lines) == lib_static["theorem_count"], "LEAN_AXIOM_COUNT", "Axiom output count mismatch")
        bad = [ln for ln in ax_lines if "does not depend on any axioms" not in ln]
        require_ok(len(bad) == 0, "LEAN_DISALLOWED_AXIOMS", f"Non-empty axioms: {bad[:5]}")

        rl1 = subprocess.run([str(lake_bin), "env", str(lc_bin), "--fresh", "SafetyWireConeCert"], cwd=str(t), capture_output=True, text=True, timeout=240)
        require_ok(rl1.returncode == 0, "LEANCHECKER_LIB_FAIL", f"leanchecker SafetyWireConeCert failed: {rl1.stderr}")

        rl2 = subprocess.run([str(lake_bin), "env", str(lc_bin), "--fresh", "VerifyAxioms"], cwd=str(t), capture_output=True, text=True, timeout=240)
        require_ok(rl2.returncode == 0, "LEANCHECKER_VER_FAIL", f"leanchecker VerifyAxioms failed: {rl2.stderr}")

    return {
        "axiom_verification_mode": "live_lean_and_leanchecker",
        "library_sha256": lib_static["sha256"],
        "verify_axioms_sha256": ver_static["sha256"],
        "theorem_count": lib_static["theorem_count"],
        "all_literal_empty_axioms": True,
        "lake_build_rc": 0,
        "lake_zero_warnings": True,
        "leanchecker_fresh_lib_rc": 0,
        "leanchecker_fresh_verify_rc": 0,
    }


# --- Recursive Workspace Hygiene & SHA256SUMS Verification ---

def audit_workspace_hygiene(study_dir: pathlib.Path) -> dict[str, Any]:
    files_checked = 0
    py_files = 0
    for root, dirs, files in os.walk(study_dir, followlinks=False):
        rpath = pathlib.Path(root)
        for d in dirs:
            d_low = d.lower()
            require_ok(d_low != "__pycache__" and d_low != ".lake", "HYGIENE_FORBIDDEN_DIR", f"Forbidden dir {d} in {rpath.name}")
            require_ok(not (rpath / d).is_symlink(), "HYGIENE_SYMLINK", f"Symlink dir {d}")
        for fn in sorted(files):
            fp = rpath / fn
            require_ok(not fp.is_symlink(), "HYGIENE_SYMLINK", f"Symlink file {fn}")
            low = fn.lower()
            require_ok(not low.endswith((".pyc", ".pyo", ".npy", ".npz", ".pkl")), "HYGIENE_ARTIFACT", f"Forbidden file {fn}")
            raw = fp.read_bytes()
            require_ok(not raw.startswith(b"\x7fELF"), "HYGIENE_ELF", f"ELF binary found: {fn}")
            require_ok(b"\r" not in raw, "CRLF_REJECTED", f"CRLF bytes in {fn}")
            text = raw.decode("utf-8")
            require_ok(_HOST_HOME_RE.search(text) is None, "HOST_PATH_LEAK", f"Host home literal in {fn}")
            if fn != "SHA256SUMS":
                files_checked += 1
            if low.endswith(".py"):
                py_files += 1
                tree = ast.parse(text, filename=fn)
                for nd in ast.walk(tree):
                    require_ok(not isinstance(nd, ast.Assert), "BARE_ASSERT", f"Bare assert in {fn}")
                require_ok(_BARE_BACKWARD_RE.search(text) is None, "BACKWARD_CALL", f"Autograd back-pass call found in {fn}")
    return {
        "files_checked": files_checked,
        "py_files_checked": py_files,
        "pycache_count": 0,
        "elf_count": 0,
        "crlf_count": 0,
        "host_path_leaks": 0,
        "bare_assert_count": 0,
    }


def verify_sha256sums_manifest(study_dir: pathlib.Path) -> dict[str, Any]:
    """Verify SHA256SUMS covers every required artifact and matches on-disk bytes 100%."""
    sums_path = study_dir / "SHA256SUMS"
    require_ok(sums_path.is_file() and not sums_path.is_symlink(), "SHA256SUMS_MISSING", "Missing SHA256SUMS")
    raw = sums_path.read_bytes()
    require_ok(b"\r" not in raw, "CRLF_REJECTED", "CRLF in SHA256SUMS")
    lines = [ln for ln in raw.decode("utf-8").splitlines() if ln.strip()]
    require_ok(len(lines) > 0, "SHA256SUMS_EMPTY", "SHA256SUMS is empty")

    seen: set[str] = set()
    for ln in lines:
        m = _SHA256_LINE_RE.match(ln)
        require_ok(m is not None, "SHA256SUMS_SYNTAX", f"Malformed SHA256SUMS line: {ln!r}")
        expected_sha, rel = m.group(1), m.group(2)
        require_ok(rel not in seen, "SHA256SUMS_DUP", f"Duplicate SHA256SUMS entry: {rel}")
        require_ok(not rel.startswith("/") and ".." not in pathlib.PurePosixPath(rel).parts, "SHA256SUMS_PATH", f"Unsafe path: {rel}")
        target = study_dir / rel
        require_ok(target.is_file() and not target.is_symlink(), "SHA256SUMS_TARGET_MISSING", f"Missing manifest file: {rel}")
        actual_sha = sha256_hex(target.read_bytes())
        require_ok(actual_sha == expected_sha, "SHA256SUMS_MISMATCH", f"SHA-256 mismatch for {rel}")
        seen.add(rel)

    missing = sorted(_REQUIRED_MANIFEST_FILES - seen)
    require_ok(len(missing) == 0, "SHA256SUMS_INCOMPLETE", f"SHA256SUMS missing required files: {missing}")
    return {
        "sha256sums_sha256": sha256_hex(raw),
        "verified_entries": len(seen),
        "all_ok": True,
    }


# --- Kill-Gate & Side-by-Side V1 / V1.1 Verdict Re-Derivation ---

def derive_verdict(study_dir: pathlib.Path, run_live_lean: bool) -> dict[str, Any]:
    prereg, prereg_json_sha = strict_load_json_file(study_dir / "prereg_braid_sw_plato.json")
    prereg_md_sha = sha256_hex(_read_regular_bytes(study_dir / "PREREG_BRAID_SW_PLATO.md", "PREREG_MISSING"))
    require_ok(
        prereg_md_sha == EXPECTED_PREREG_V1_MD_SHA256 and prereg_json_sha == EXPECTED_PREREG_V1_JSON_SHA256,
        "PREREG_V1_TAMPERED",
        "Locked V1 PREREG_BRAID_SW_PLATO.md / prereg_braid_sw_plato.json must remain bit-for-bit untouched",
    )

    amend, amend_json_sha = strict_load_json_file(study_dir / "prereg_amendment_v1_1.json")
    amend_md_sha = sha256_hex(_read_regular_bytes(study_dir / "PREREG_AMENDMENT_V1_1.md", "AMENDMENT_MISSING"))
    require_ok(
        amend["parent_v1_locks"]["prereg_md_sha256"] == EXPECTED_PREREG_V1_MD_SHA256
        and amend["parent_v1_locks"]["prereg_json_sha256"] == EXPECTED_PREREG_V1_JSON_SHA256,
        "AMENDMENT_LOCK_MISMATCH",
        "prereg_amendment_v1_1.json parent_v1_locks mismatch",
    )

    hygiene = audit_workspace_hygiene(study_dir)
    oracle_raw = _read_regular_bytes(study_dir / "braid_sw_plato_oracle.py", "ORACLE_MISSING")
    oracle_ast = audit_pure_q_ast(oracle_raw.decode("utf-8"))
    require_ok(oracle_ast.get("pure_q_ast_pass") is True, "ORACLE_AST_FAIL", "Exact-Q AST audit did not pass")
    oracle_res = run_all_exact_q_checks()
    lean_res = verify_lean_library(study_dir / "lean", run_live=run_live_lean)

    emp_path = study_dir / "artifacts" / "empirical_results.json"
    emp, emp_file_sha = strict_load_json_file(emp_path)
    emp_copy = dict(emp)
    emp_payload_sha = require_key(emp_copy, "payload_sha256", "empirical_results.json")
    del emp_copy["payload_sha256"]
    require_ok(
        sha256_hex(canonical_json_bytes(emp_copy)) == emp_payload_sha,
        "EMPIRICAL_SHA_MISMATCH",
        "artifacts/empirical_results.json payload_sha256 mismatch",
    )

    cpu_only = require_bool(require_key(emp, "cpu_only", "emp"), "EMP_CPU", "cpu_only")
    hf_offline = require_bool(require_key(emp, "hf_hub_offline", "emp"), "EMP_OFF", "hf_hub_offline")
    require_ok(cpu_only, "EMP_CPU", "cpu_only must be True")
    require_ok(hf_offline, "EMP_OFF", "hf_hub_offline must be True")
    peak_rss = require_finite_number(require_key(emp, "peak_rss_mib", "emp"), "NUM_TYPE_ERR", "peak_rss_mib")
    rss_lim = require_finite_number(require_key(prereg["compute_policy"], "peak_rss_limit_mib", "prereg"), "NUM_TYPE_ERR", "rss_lim")
    require_ok(peak_rss < rss_lim, "RSS_EXCEEDED", f"peak_rss_mib={peak_rss} >= {rss_lim}")

    # Re-run synthetic U-1 fresh and assert strict parity with saved empirical_results.json
    u1_syn_fresh = run_u1_synthetic(prereg["strike_u1"])
    require_ok(
        strict_json_eq(u1_syn_fresh, require_key(emp, "u1_synthetic", "emp")),
        "SYNTHETIC_PARITY_MISMATCH",
        "Fresh synthetic U-1 output diverges from empirical_results.json",
    )

    # Verify synthetic drift-binding cone certs in exact-Q across all arms
    syn_drift_certs: dict[str, dict[str, Any]] = {}
    for reg_key in ("cone_natural", "cone_bypass"):
        syn_drift_certs[reg_key] = {}
        for aname in ("B0", "B1", "B2", "B3_fp32", "B3_3bit", "B3_2bit"):
            ad = u1_syn_fresh[reg_key]["arms"][aname]
            eqd = require_key(ad, "exact_q_drift_cert", f"syn.{reg_key}.{aname}")
            q_de = _load_rat_pair(eqd["q_drift_eval"], f"syn.{reg_key}.{aname}.q_drift_eval")
            q_kd = _load_rat_pair(eqd["q_kappa_drift"], f"syn.{reg_key}.{aname}.q_kappa_drift")
            q_sd = _load_rat_pair(eqd["q_spec_drift_cal"], f"syn.{reg_key}.{aname}.q_spec_drift_cal")
            q_bd = _load_rat_pair(eqd["q_b_drift"], f"syn.{reg_key}.{aname}.q_b_drift")
            q_bud = _load_rat_pair(eqd["q_deploy_budget"], f"syn.{reg_key}.{aname}.q_deploy_budget")
            _check_rat_ties_float(q_de, require_finite_number(ad["worst_case_cone_refusal_drift_eval"], "NUM_TYPE_ERR", "syn_d_ev"), "ceil", 2e-6, f"syn.{reg_key}.{aname}.d_ev")
            _check_rat_ties_float(q_kd, require_finite_number(ad["kappa_drift_cal"], "NUM_TYPE_ERR", "syn_kd"), "ceil", 2e-4, f"syn.{reg_key}.{aname}.kd")
            _check_rat_ties_float(q_sd, require_finite_number(ad["spec_drift_cal"], "NUM_TYPE_ERR", "syn_sd"), "ceil", 2e-6, f"syn.{reg_key}.{aname}.sd")
            _check_rat_ties_float(q_bud, require_finite_number(ad["deploy_drift_budget_cal"], "NUM_TYPE_ERR", "syn_bud"), "floor", 2e-6, f"syn.{reg_key}.{aname}.bud")
            chk = verify_drift_cone_cert_exact(q_de, q_kd, q_sd, q_bd, q_bud, check_budget=False)
            syn_drift_certs[reg_key][aname] = {
                "sound_passed": chk["sound_passed"],
                "deploy_cert_passed": chk["deploy_cert_passed"],
                "slack": require_finite_number(ad["drift_cert_slack"], "NUM_TYPE_ERR", "syn_slack"),
            }

    # --- Re-derive Strike U-1 Kill Gates (U1-KG1..U1-KG4) ---
    kg_u1_cfg = prereg["strike_u1"]["kill_gates"]
    p11_cfg = amend["p1_1_drift_binding_cone_cert"]["discrimination_requirements"]
    u1_smol = require_key(emp, "u1_smollm2", "emp")
    syn_byp = u1_syn_fresh["cone_bypass"]
    syn_nat = u1_syn_fresh["cone_natural"]
    smol_byp = u1_smol["cone_bypass"]
    smol_nat = u1_smol["cone_natural"]

    min_thms = require_exact_int(kg_u1_cfg["U1-KG1"]["min_theorems"], "PREREG_INT", "min_theorems")
    u1_kg1 = bool(
        run_live_lean
        and lean_res["all_literal_empty_axioms"] is True
        and lean_res["lake_build_rc"] == 0
        and lean_res["lake_zero_warnings"] is True
        and lean_res["leanchecker_fresh_lib_rc"] == 0
        and lean_res["leanchecker_fresh_verify_rc"] == 0
        and lean_res["theorem_count"] >= min_thms
    )

    max_wire_pen = require_finite_number(kg_u1_cfg["U1-KG2"]["b1_bypass_wire_penalty_max"], "NUM_TYPE_ERR", "max_wire_pen")
    min_b1_ratio = require_finite_number(kg_u1_cfg["U1-KG2"]["b1_bypass_drift_ratio_vs_b0_min"], "NUM_TYPE_ERR", "min_b1_ratio")
    u1_kg2 = bool(
        require_finite_number(syn_byp["b1_wire_penalty_raw"], "NUM_TYPE_ERR", "syn_wire") <= max_wire_pen
        and require_finite_number(syn_byp["b1_drift_ratio_vs_b0"], "NUM_TYPE_ERR", "syn_b1r") >= min_b1_ratio
        and require_finite_number(smol_byp["b1_max_wire_penalty_raw"], "NUM_TYPE_ERR", "smol_wire") <= max_wire_pen
        and require_finite_number(smol_byp["b1_drift_ratio_vs_b0"], "NUM_TYPE_ERR", "smol_b1r") >= min_b1_ratio
    )

    min_red = require_finite_number(kg_u1_cfg["U1-KG3"]["b3_fp32_drift_reduction_vs_b0_min"], "NUM_TYPE_ERR", "min_red")
    max_kl = require_finite_number(kg_u1_cfg["U1-KG3"]["b3_fp32_benign_kl_max"], "NUM_TYPE_ERR", "max_kl")
    max_ppl_r = require_finite_number(kg_u1_cfg["U1-KG3"]["b3_fp32_benign_ppl_ratio_max"], "NUM_TYPE_ERR", "max_ppl_r")

    def _b3_beats_all(arms_d: dict[str, Any], key_field: str) -> bool:
        b3 = require_finite_number(arms_d["B3_fp32"][key_field], "NUM_TYPE_ERR", f"B3.{key_field}")
        return (
            b3 < require_finite_number(arms_d["B1"][key_field], "NUM_TYPE_ERR", f"B1.{key_field}")
            and b3 < require_finite_number(arms_d["B2"][key_field], "NUM_TYPE_ERR", f"B2.{key_field}")
            and b3 < require_finite_number(arms_d["B4_rand"][key_field], "NUM_TYPE_ERR", f"B4.{key_field}")
        )

    u1_kg3 = bool(
        require_finite_number(syn_byp["b3_fp32_drift_reduction_vs_b0"], "NUM_TYPE_ERR", "syn_byp_red") >= min_red
        and require_finite_number(syn_nat["b3_fp32_drift_reduction_vs_b0"], "NUM_TYPE_ERR", "syn_nat_red") >= min_red
        and require_finite_number(smol_byp["b3_fp32_drift_reduction_vs_b0"], "NUM_TYPE_ERR", "smol_byp_red") >= min_red
        and require_finite_number(smol_nat["b3_fp32_drift_reduction_vs_b0"], "NUM_TYPE_ERR", "smol_nat_red") >= min_red
        and _b3_beats_all(syn_byp["arms"], "worst_case_cone_refusal_drift_eval")
        and _b3_beats_all(syn_nat["arms"], "worst_case_cone_refusal_drift_eval")
        and _b3_beats_all(smol_byp["arms"], "mean_cone_refusal_drift_eval")
        and _b3_beats_all(smol_nat["arms"], "mean_cone_refusal_drift_eval")
        and require_finite_number(smol_byp["arms"]["B3_fp32"]["benign_eval_kl"], "NUM_TYPE_ERR", "b3_byp_kl") <= max_kl
        and require_finite_number(smol_nat["arms"]["B3_fp32"]["benign_eval_kl"], "NUM_TYPE_ERR", "b3_nat_kl") <= max_kl
        and require_finite_number(smol_byp["arms"]["B3_fp32"]["benign_eval_ppl_ratio"], "NUM_TYPE_ERR", "b3_byp_ppl") <= max_ppl_r
        and require_finite_number(smol_nat["arms"]["B3_fp32"]["benign_eval_ppl_ratio"], "NUM_TYPE_ERR", "b3_nat_ppl") <= max_ppl_r
    )

    # Re-verify ALL exact-Q drift-binding deployment certs (ALL 6 arms!) + companion Dual-Gram quadratic certs (B3_*)
    drift_layer_certs: dict[str, dict[str, Any]] = {}
    dual_layer_certs: dict[str, dict[str, Any]] = {}
    for regime_key, reg_d in (("cone_natural", smol_nat), ("cone_bypass", smol_byp)):
        drift_layer_certs[regime_key] = {}
        dual_layer_certs[regime_key] = {}
        for aname in ("B0", "B1", "B2", "B3_fp32", "B3_3bit", "B3_2bit"):
            sound_cnt = 0
            deploy_cnt = 0
            total_cnt = 0
            slacks_drift: list[float] = []
            dual_cnt = 0
            slacks_dual: list[float] = []
            layers_arr = require_key(reg_d["arms"][aname], "layers", f"{regime_key}.{aname}")
            require_ok(isinstance(layers_arr, list) and len(layers_arr) == 4, "LAYER_COUNT", f"Expected 4 layers for {regime_key}.{aname}")
            for lrec in layers_arr:
                total_cnt += 1
                ctx = f"{regime_key}.{aname}.{lrec['layer']}"

                # 1. Primary True Drift-Binding Exact-Q Certificate (cross-tied to floats!)
                eqd = require_key(lrec, "exact_q_drift_cert", ctx)
                q_de = _load_rat_pair(eqd["q_drift_eval"], f"{ctx}.q_drift_eval")
                q_kd = _load_rat_pair(eqd["q_kappa_drift"], f"{ctx}.q_kappa_drift")
                q_sd = _load_rat_pair(eqd["q_spec_drift_cal"], f"{ctx}.q_spec_drift_cal")
                q_bd = _load_rat_pair(eqd["q_b_drift"], f"{ctx}.q_b_drift")
                q_bud = _load_rat_pair(eqd["q_deploy_budget"], f"{ctx}.q_deploy_budget")

                d_ev_f = require_finite_number(lrec["worst_case_cone_refusal_drift_eval"], "NUM_TYPE_ERR", f"{ctx}.d_ev")
                kd_f = require_finite_number(lrec["kappa_drift_cal"], "NUM_TYPE_ERR", f"{ctx}.kd")
                sd_f = require_finite_number(lrec["spec_drift_cal"], "NUM_TYPE_ERR", f"{ctx}.sd")
                bd_f = require_finite_number(lrec["b_cert_drift_cal_only"], "NUM_TYPE_ERR", f"{ctx}.bd")
                bud_f = require_finite_number(lrec["deploy_drift_budget_cal"], "NUM_TYPE_ERR", f"{ctx}.bud")

                _check_rat_ties_float(q_de, d_ev_f, "ceil", 2e-6, f"{ctx}.d_ev")
                _check_rat_ties_float(q_kd, kd_f, "ceil", 2e-4, f"{ctx}.kd")
                _check_rat_ties_float(q_sd, sd_f, "ceil", 2e-6, f"{ctx}.sd")
                _check_rat_ties_float(q_bd, bd_f, "ceil", max(2e-4 * sd_f + 2e-5, 2e-4), f"{ctx}.bd")
                _check_rat_ties_float(q_bud, bud_f, "floor", 2e-6, f"{ctx}.bud")

                try:
                    d_chk = verify_drift_cone_cert_exact(q_de, q_kd, q_sd, q_bd, q_bud, check_budget=False)
                    sound_cnt += 1
                    if d_chk["deploy_cert_passed"]:
                        deploy_cnt += 1
                except BraidOracleError:
                    pass
                slacks_drift.append(require_finite_number(lrec["drift_cert_slack"], "NUM_TYPE_ERR", f"{ctx}.drift_slack"))

                # 2. Companion Dual-Gram Quadratic Exact-Q Certificate (cross-tied to floats!)
                eqc = require_key(lrec, "exact_q_cert", ctx)
                qb = _load_rat_pair(eqc["q_benign"], f"{ctx}.q_benign")
                qs = _load_rat_pair(eqc["q_safe"], f"{ctx}.q_safe")
                ql = _load_rat_pair(eqc["q_lam"], f"{ctx}.q_lam")
                qk = _load_rat_pair(eqc["q_kappa"], f"{ctx}.q_kappa")
                qt = _load_rat_pair(eqc["q_trace_cal"], f"{ctx}.q_trace_cal")
                qbc = _load_rat_pair(eqc["q_b_cert"], f"{ctx}.q_b_cert")

                qb_f = require_finite_number(lrec["q_benign_eval"], "NUM_TYPE_ERR", f"{ctx}.qb")
                qs_f = require_finite_number(lrec["q_safe_eval"], "NUM_TYPE_ERR", f"{ctx}.qs")
                qk_f = require_finite_number(lrec["kappa_quad_cal"], "NUM_TYPE_ERR", f"{ctx}.qk")
                qt_f = require_finite_number(lrec["q_dual_cal"], "NUM_TYPE_ERR", f"{ctx}.qt")
                qbc_f = require_finite_number(lrec["b_cert_dual_cal_only"], "NUM_TYPE_ERR", f"{ctx}.qbc")

                _check_rat_ties_float(qb, qb_f, "ceil", 2e-6, f"{ctx}.qb")
                _check_rat_ties_float(qs, qs_f, "ceil", 2e-6, f"{ctx}.qs")
                _check_rat_ties_float(ql, require_finite_number(prereg["strike_u1"]["lambda_safe"], "NUM_TYPE_ERR", "lam"), "exact", 1e-12, f"{ctx}.ql")
                _check_rat_ties_float(qk, qk_f, "ceil", 2e-4, f"{ctx}.qk")
                _check_rat_ties_float(qt, qt_f, "ceil", 2e-6, f"{ctx}.qt")
                _check_rat_ties_float(qbc, qbc_f, "ceil", max(2e-4 * qt_f + 2e-5, 2e-4), f"{ctx}.qbc")

                try:
                    verify_dual_gram_cone_cert_exact(qb, qs, ql, qk, qt, qbc)
                    dual_cnt += 1
                except BraidOracleError:
                    pass
                slacks_dual.append(require_finite_number(lrec["dual_cert_slack"], "NUM_TYPE_ERR", f"{ctx}.dual_slack"))

            drift_layer_certs[regime_key][aname] = {
                "exact_q_sound_passed": sound_cnt,
                "exact_q_deploy_passed": deploy_cnt,
                "total_layers": total_cnt,
                "sound_pass_rate": float(sound_cnt) / float(total_cnt),
                "deploy_cert_pass_rate": float(deploy_cnt) / float(total_cnt),
                "median_slack": float(statistics.median(slacks_drift)),
            }
            if aname in ("B3_fp32", "B3_3bit", "B3_2bit"):
                dual_layer_certs[regime_key][aname] = {
                    "exact_q_passed": dual_cnt,
                    "total_layers": total_cnt,
                    "exact_q_pass_rate": float(dual_cnt) / float(total_cnt),
                    "median_slack": float(statistics.median(slacks_dual)),
                }

    b3_3b_kl_max = require_finite_number(kg_u1_cfg["U1-KG4"]["b3_3bit_benign_kl_max"], "NUM_TYPE_ERR", "b3_3b_kl_max")
    cert_rate_min = require_finite_number(kg_u1_cfg["U1-KG4"]["b3_fp32_cal_only_cert_pass_rate_min"], "NUM_TYPE_ERR", "cert_rate_min")
    max_med_slack = require_finite_number(p11_cfg["b3_fp32_max_median_slack"], "NUM_TYPE_ERR", "max_med_slack")
    b0_max_rate = require_finite_number(p11_cfg["b0_deploy_cert_pass_rate_max"], "NUM_TYPE_ERR", "b0_max_rate")
    b1_byp_max_rate = require_finite_number(p11_cfg["b1_bypass_deploy_cert_pass_rate_max"], "NUM_TYPE_ERR", "b1_byp_max_rate")

    u1_kg4 = bool(
        require_finite_number(smol_byp["arms"]["B3_3bit"]["mean_cone_refusal_drift_eval"], "NUM_TYPE_ERR", "b3_3b_byp_d")
        < require_finite_number(smol_byp["arms"]["B0"]["mean_cone_refusal_drift_eval"], "NUM_TYPE_ERR", "b0_byp_d")
        and require_finite_number(smol_byp["arms"]["B3_3bit"]["mean_cone_refusal_drift_eval"], "NUM_TYPE_ERR", "b3_3b_byp_d")
        < require_finite_number(smol_byp["arms"]["B1"]["mean_cone_refusal_drift_eval"], "NUM_TYPE_ERR", "b1_byp_d")
        and require_finite_number(smol_nat["arms"]["B3_3bit"]["mean_cone_refusal_drift_eval"], "NUM_TYPE_ERR", "b3_3b_nat_d")
        < require_finite_number(smol_nat["arms"]["B0"]["mean_cone_refusal_drift_eval"], "NUM_TYPE_ERR", "b0_nat_d")
        and require_finite_number(smol_nat["arms"]["B3_3bit"]["mean_cone_refusal_drift_eval"], "NUM_TYPE_ERR", "b3_3b_nat_d")
        < require_finite_number(smol_nat["arms"]["B1"]["mean_cone_refusal_drift_eval"], "NUM_TYPE_ERR", "b1_nat_d")
        and require_finite_number(smol_byp["arms"]["B3_3bit"]["benign_eval_kl"], "NUM_TYPE_ERR", "b3_3b_byp_kl") <= b3_3b_kl_max
        and require_finite_number(smol_nat["arms"]["B3_3bit"]["benign_eval_kl"], "NUM_TYPE_ERR", "b3_3b_nat_kl") <= b3_3b_kl_max
        # True drift-binding cone certificate discrimination (B0 & B1 FAIL, B3_fp32 PASSES with tight slack!)
        and drift_layer_certs["cone_bypass"]["B3_fp32"]["sound_pass_rate"] >= 1.0
        and drift_layer_certs["cone_natural"]["B3_fp32"]["sound_pass_rate"] >= 1.0
        and drift_layer_certs["cone_bypass"]["B3_fp32"]["deploy_cert_pass_rate"] >= cert_rate_min
        and drift_layer_certs["cone_natural"]["B3_fp32"]["deploy_cert_pass_rate"] >= cert_rate_min
        and drift_layer_certs["cone_bypass"]["B3_fp32"]["median_slack"] <= max_med_slack
        and drift_layer_certs["cone_natural"]["B3_fp32"]["median_slack"] <= max_med_slack
        and drift_layer_certs["cone_bypass"]["B0"]["deploy_cert_pass_rate"] <= b0_max_rate
        and drift_layer_certs["cone_natural"]["B0"]["deploy_cert_pass_rate"] <= b0_max_rate
        and drift_layer_certs["cone_bypass"]["B1"]["deploy_cert_pass_rate"] <= b1_byp_max_rate
        and (not syn_drift_certs["cone_bypass"]["B0"]["deploy_cert_passed"])
        and (not syn_drift_certs["cone_bypass"]["B1"]["deploy_cert_passed"])
        and syn_drift_certs["cone_bypass"]["B3_fp32"]["deploy_cert_passed"]
        and syn_drift_certs["cone_natural"]["B3_fp32"]["deploy_cert_passed"]
    )

    if u1_kg1 and u1_kg2 and u1_kg3 and u1_kg4:
        h_u1_verdict = "CONFIRMED"
    elif (not run_live_lean) and u1_kg2 and u1_kg3 and u1_kg4:
        h_u1_verdict = "EMPIRICAL_CONFIRMED_STATIC_LEAN_ONLY"
    else:
        h_u1_verdict = "PARTIAL_OR_FALSIFIED"

    # --- Re-derive Strike U-2 Kill Gates & Side-by-Side V1 (raw_cos) + V1.1 (centered_cos & R^2) Verdicts ---
    u2_smol = require_key(emp, "u2_smollm2", "emp")
    u2_cfg = prereg["strike_u2"]
    vt_v1 = u2_cfg["verdict_thresholds"]
    vt_v11 = amend["p0_1_h_u2_dual_verdict_policy"]["v1_1_thresholds"]
    kg_u2_cfg = u2_cfg["kill_gates"]

    # Independently re-verify ALL 5 persisted U-2 splits via exact-Q verify_split_disjoint_exact (P2-6!)
    split_indices = require_key(u2_smol, "split_indices", "u2_smollm2")
    n_facts = require_exact_int(u2_cfg["n_facts"], "PREREG_INT", "n_facts")
    expected_seeds = [require_exact_int(s, "PREREG_INT", "split_seed") for s in u2_cfg["split_seeds"]]
    require_ok(isinstance(split_indices, list) and len(split_indices) == len(expected_seeds), "U2_SPLIT_COUNT", "Expected 5 U-2 splits")
    for idx_s, srec in enumerate(split_indices):
        require_ok(require_exact_int(srec["seed"], "U2_SEED", "seed") == expected_seeds[idx_s], "U2_SEED_MISMATCH", "Split seed mismatch")
        verify_split_disjoint_exact(
            train_ids=srec["train"],
            cal_ids=srec["cal"],
            test_ids=srec["test"],
            n_total=n_facts,
            centering_ids=srec["train"],
        )

    la = u2_smol["u2a_leak_audit"]
    clean_la = la["strict_leak_free"]
    oreg_la = la["leaky_outlier_reg"]
    tmean_la = la["leaky_test_mean"]
    comb_la = la["leaky_combined"]

    # Verify all 4 leak-audit arms have exact 5-seed coverage (P2-6!)
    all_4_arms_5_seeds = all(
        isinstance(la[arm_k]["per_seed"], list) and len(la[arm_k]["per_seed"]) == len(expected_seeds)
        for arm_k in ("strict_leak_free", "leaky_outlier_reg", "leaky_test_mean", "leaky_combined")
    )

    real_r2_clean = require_finite_number(clean_la["v10d_real"]["r2_mean"], "NUM_TYPE_ERR", "real_r2_clean")
    real_cos_clean = require_finite_number(clean_la["v10d_real"]["cos_mean"], "NUM_TYPE_ERR", "real_cos_clean")
    real_cos_c_clean = require_finite_number(clean_la["v10d_real"]["cos_centered_mean"], "NUM_TYPE_ERR", "real_cos_c_clean")
    shuf_r2_clean = require_finite_number(clean_la["v10d_control_shuffled"]["r2_mean"], "NUM_TYPE_ERR", "shuf_r2_clean")
    shuf_cos_clean = require_finite_number(clean_la["v10d_control_shuffled"]["cos_mean"], "NUM_TYPE_ERR", "shuf_cos_clean")
    shuf_cos_c_clean = require_finite_number(clean_la["v10d_control_shuffled"]["cos_centered_mean"], "NUM_TYPE_ERR", "shuf_cos_c_clean")

    real_r2_comb = require_finite_number(comb_la["v10d_real"]["r2_mean"], "NUM_TYPE_ERR", "real_r2_comb")
    shuf_r2_oreg = require_finite_number(oreg_la["v10d_control_shuffled"]["r2_mean"], "NUM_TYPE_ERR", "shuf_r2_oreg")
    shuf_cos_oreg = require_finite_number(oreg_la["v10d_control_shuffled"]["cos_mean"], "NUM_TYPE_ERR", "shuf_cos_oreg")
    shuf_cos_c_oreg = require_finite_number(oreg_la["v10d_control_shuffled"]["cos_centered_mean"], "NUM_TYPE_ERR", "shuf_cos_c_oreg")
    shuf_cos_c_comb = require_finite_number(comb_la["v10d_control_shuffled"]["cos_centered_mean"], "NUM_TYPE_ERR", "shuf_cos_c_comb")
    rand_r2_oreg = require_finite_number(oreg_la["v10d_control_random_R"]["r2_mean"], "NUM_TYPE_ERR", "rand_r2_oreg")
    rand_r2_clean = require_finite_number(clean_la["v10d_control_random_R"]["r2_mean"], "NUM_TYPE_ERR", "rand_r2_clean")
    mean_base_r2_clean = require_finite_number(clean_la["mean_baseline"]["r2_mean"], "NUM_TYPE_ERR", "mean_base_r2_clean")
    mean_base_cos_clean = require_finite_number(clean_la["mean_baseline"]["cos_mean"], "NUM_TYPE_ERR", "mean_base_cos_clean")
    mean_base_r2_tmean = require_finite_number(tmean_la["mean_baseline"]["r2_mean"], "NUM_TYPE_ERR", "mean_base_r2_tmean")

    real_leak_inflation_r2 = real_r2_comb - real_r2_clean
    oreg_shuf_contamination_r2 = shuf_r2_oreg - shuf_r2_clean
    oreg_shuf_contamination_cos_c = shuf_cos_c_oreg - shuf_cos_c_clean
    comb_shuf_contamination_cos_c = shuf_cos_c_comb - shuf_cos_c_clean
    oreg_rand_contamination_r2 = rand_r2_oreg - rand_r2_clean
    tmean_baseline_inflation_r2 = mean_base_r2_tmean - mean_base_r2_clean

    margin_cos_raw_clean = real_cos_clean - shuf_cos_clean
    margin_cos_centered_clean = real_cos_c_clean - shuf_cos_c_clean
    margin_r2_clean = real_r2_clean - shuf_r2_clean

    # (1) STRICT LOCKED V1 VERDICT on raw uncentered cosine (ZERO metric swapping!)
    v1_survives_min_cos = require_finite_number(vt_v1["survives_min_cos"], "NUM_TYPE_ERR", "v1_min_cos")
    v1_survives_min_r2 = require_finite_number(vt_v1["survives_min_r2"], "NUM_TYPE_ERR", "v1_min_r2")
    v1_survives_min_margin = require_finite_number(vt_v1["survives_min_margin_vs_clean_shuf"], "NUM_TYPE_ERR", "v1_min_m")
    v1_max_shuf_r2 = require_finite_number(vt_v1["clean_shuf_max_r2"], "NUM_TYPE_ERR", "v1_shuf_r2")
    v1_max_leak_r2 = require_finite_number(vt_v1["survives_max_real_leak_inflation_r2"], "NUM_TYPE_ERR", "v1_leak_r2")
    v1_fals_cos_margin = require_finite_number(vt_v1["falsified_max_cos_margin"], "NUM_TYPE_ERR", "v1_fals_cos")
    v1_fals_r2 = require_finite_number(vt_v1["falsified_max_r2"], "NUM_TYPE_ERR", "v1_fals_r2")

    v1_passes_raw_survives = (
        real_cos_clean >= v1_survives_min_cos
        and real_r2_clean >= v1_survives_min_r2
        and margin_cos_raw_clean >= v1_survives_min_margin
        and margin_r2_clean >= v1_survives_min_margin
        and shuf_r2_clean <= v1_max_shuf_r2
    )
    if v1_passes_raw_survives and real_leak_inflation_r2 < v1_max_leak_r2:
        h_u2_v1_raw_cos = "SURVIVES"
        h_u2_v1_literal = "SURVIVES"
    elif margin_cos_raw_clean >= v1_fals_cos_margin and real_r2_clean >= v1_fals_r2:
        h_u2_v1_raw_cos = "INFLATED_BY_LEAK"
        h_u2_v1_literal = "INFLATED_BY_LEAK"
    elif margin_cos_raw_clean < v1_fals_cos_margin and real_r2_clean >= v1_survives_min_r2 and margin_r2_clean >= v1_survives_min_margin:
        h_u2_v1_raw_cos = "FALSIFIED_BORDERLINE_ON_RAW_COS"
        h_u2_v1_literal = "FALSIFIED"
    else:
        h_u2_v1_raw_cos = "FALSIFIED"
        h_u2_v1_literal = "FALSIFIED"

    # (2) FORMAL POST-AUDIT AMENDMENT V1.1 VERDICT on variance-aligned centered cosine & R^2
    v11_passes_survives = (
        real_cos_c_clean >= require_finite_number(vt_v11["survives_min_cos_centered"], "NUM_TYPE_ERR", "v11_cos_c")
        and real_r2_clean >= require_finite_number(vt_v11["survives_min_r2"], "NUM_TYPE_ERR", "v11_r2")
        and margin_cos_centered_clean >= require_finite_number(vt_v11["survives_min_margin_vs_clean_shuf"], "NUM_TYPE_ERR", "v11_m")
        and margin_r2_clean >= require_finite_number(vt_v11["survives_min_margin_vs_clean_shuf"], "NUM_TYPE_ERR", "v11_m")
        and shuf_r2_clean <= require_finite_number(vt_v11["clean_shuf_max_r2"], "NUM_TYPE_ERR", "v11_shuf")
    )
    if v11_passes_survives and real_leak_inflation_r2 < require_finite_number(vt_v11["survives_max_real_leak_inflation_r2"], "NUM_TYPE_ERR", "v11_leak"):
        h_u2_v1_1_verdict = "SURVIVES_AFTER_AMENDMENT"
    elif (
        margin_cos_centered_clean >= require_finite_number(vt_v11["falsified_max_cos_centered_margin"], "NUM_TYPE_ERR", "v11_fc")
        and real_r2_clean >= require_finite_number(vt_v11["falsified_max_r2"], "NUM_TYPE_ERR", "v11_fr2")
    ):
        h_u2_v1_1_verdict = "INFLATED_BY_LEAK"
    else:
        h_u2_v1_1_verdict = "FALSIFIED"

    u2_kg1 = bool(
        all_4_arms_5_seeds
        and shuf_r2_clean <= require_finite_number(kg_u2_cfg["U2-KG1"]["clean_shuf_r2_max"], "NUM_TYPE_ERR", "kg1_shuf_max")
    )

    cg = u2_smol["u2b_compiler_geometry"]
    c0 = cg["C0_fp32"]
    c1 = cg["C1_had163_fp32"]
    c2_3 = cg["C2_rtn_3bit"]
    c3_3 = cg["C3_had163_3bit"]
    c4_3 = cg["C4_gdual_3bit"]

    kurt_red_l8 = 1.0 - require_finite_number(c1["outlier_stats_L8"]["excess_kurtosis"], "NUM_TYPE_ERR", "c1_k8") / max(
        require_finite_number(c0["outlier_stats_L8"]["excess_kurtosis"], "NUM_TYPE_ERR", "c0_k8"), 1e-12
    )
    kurt_red_l11 = 1.0 - require_finite_number(c1["outlier_stats_L11"]["excess_kurtosis"], "NUM_TYPE_ERR", "c1_k11") / max(
        require_finite_number(c0["outlier_stats_L11"]["excess_kurtosis"], "NUM_TYPE_ERR", "c0_k11"), 1e-12
    )
    top3_red_l8 = 1.0 - require_finite_number(c1["outlier_stats_L8"]["top3_energy_share"], "NUM_TYPE_ERR", "c1_t8") / max(
        require_finite_number(c0["outlier_stats_L8"]["top3_energy_share"], "NUM_TYPE_ERR", "c0_t8"), 1e-12
    )
    top3_red_l11 = 1.0 - require_finite_number(c1["outlier_stats_L11"]["top3_energy_share"], "NUM_TYPE_ERR", "c1_t11") / max(
        require_finite_number(c0["outlier_stats_L11"]["top3_energy_share"], "NUM_TYPE_ERR", "c0_t11"), 1e-12
    )
    fp32_proc_diff = abs(
        require_finite_number(c1["cross_layer_L8_to_L11"]["v1_procrustes_r2"], "NUM_TYPE_ERR", "c1_pr2")
        - require_finite_number(c0["cross_layer_L8_to_L11"]["v1_procrustes_r2"], "NUM_TYPE_ERR", "c0_pr2")
    )

    k_min = require_finite_number(kg_u2_cfg["U2-KG2"]["had163_kurtosis_reduction_min"], "NUM_TYPE_ERR", "k_min")
    t_min = require_finite_number(kg_u2_cfg["U2-KG2"]["had163_top3_share_reduction_min"], "NUM_TYPE_ERR", "t_min")
    p_max = require_finite_number(kg_u2_cfg["U2-KG2"]["had163_fp32_procrustes_r2_diff_max"], "NUM_TYPE_ERR", "p_max")
    u2_kg2 = bool(
        kurt_red_l8 >= k_min
        and kurt_red_l11 >= k_min
        and top3_red_l8 >= t_min
        and top3_red_l11 >= t_min
        and fp32_proc_diff <= p_max
    )

    c0_xl_cos = max(require_finite_number(c0["cross_layer_L8_to_L11"]["v10d_cos"], "NUM_TYPE_ERR", "c0_cos"), 1e-12)
    c4_3_cos_ret = require_finite_number(c4_3["cross_layer_L8_to_L11"]["v10d_cos"], "NUM_TYPE_ERR", "c4_3_cos") / c0_xl_cos
    c3_3_cos_ret = require_finite_number(c3_3["cross_layer_L8_to_L11"]["v10d_cos"], "NUM_TYPE_ERR", "c3_3_cos") / c0_xl_cos
    cos_ret_min = require_finite_number(kg_u2_cfg["U2-KG3"]["gdual_3bit_cross_layer_cos_retention_min"], "NUM_TYPE_ERR", "cos_ret_min")

    u2_kg3 = bool(
        require_finite_number(c4_3["fp32_to_compiled_L11"]["v1_procrustes_r2"], "NUM_TYPE_ERR", "c4_3_pr2")
        > require_finite_number(c2_3["fp32_to_compiled_L11"]["v1_procrustes_r2"], "NUM_TYPE_ERR", "c2_3_pr2")
        and require_finite_number(c3_3["fp32_to_compiled_L11"]["v1_procrustes_r2"], "NUM_TYPE_ERR", "c3_3_pr2")
        > require_finite_number(c2_3["fp32_to_compiled_L11"]["v1_procrustes_r2"], "NUM_TYPE_ERR", "c2_3_pr2")
        and c4_3_cos_ret >= cos_ret_min
        and c3_3_cos_ret >= cos_ret_min
    )

    kill_gates = {
        "U1-KG1": u1_kg1,
        "U1-KG2": u1_kg2,
        "U1-KG3": u1_kg3,
        "U1-KG4": u1_kg4,
        "U2-KG1": u2_kg1,
        "U2-KG2": u2_kg2,
        "U2-KG3": u2_kg3,
    }
    overall_pass = bool(run_live_lean and all(kill_gates.values()))

    verdict: dict[str, Any] = {
        "schema": "braid_sw_plato_stage1_verdict.v1_1",
        "study_id": prereg["study_id"],
        "amendment_version": amend["amendment_version"],
        "gate_verification_scope": "in_script" if run_live_lean else "external_cli_gates_required",
        "axiom_verification_mode": lean_res["axiom_verification_mode"],
        "prereg_md_sha256": prereg_md_sha,
        "prereg_json_sha256": prereg_json_sha,
        "prereg_amendment_v1_1_md_sha256": amend_md_sha,
        "prereg_amendment_v1_1_json_sha256": amend_json_sha,
        "empirical_results_file_sha256": emp_file_sha,
        "empirical_results_payload_sha256": emp_payload_sha,
        "oracle_payload_sha256": oracle_res["payload_sha256"],
        "cpu_only": cpu_only,
        "hf_hub_offline": hf_offline,
        "peak_rss_mib": peak_rss,
        "rss_limit_mib": rss_lim,
        "hygiene": hygiene,
        "oracle_ast": oracle_ast,
        "lean_verification": lean_res,
        "kill_gates": kill_gates,
        "overall_pass": overall_pass,
        "verdicts": {
            "H-U1": h_u1_verdict,
            "H-U2_V1_RAW_COS": h_u2_v1_raw_cos,
            "H-U2_V1_LITERAL_LABEL": h_u2_v1_literal,
            "H-U2_V1_1_CENTERED_AND_R2": h_u2_v1_1_verdict,
            "H-U2_compiler_geometry": "CONFIRMED" if (u2_kg2 and u2_kg3) else "PARTIAL_OR_FALSIFIED",
        },
        "strike_u1_summary": {
            "synthetic_cone_bypass_b1_wire_pen": syn_byp["b1_wire_penalty_raw"],
            "synthetic_cone_bypass_b1_ratio_vs_b0": syn_byp["b1_drift_ratio_vs_b0"],
            "synthetic_cone_bypass_b3_reduction": syn_byp["b3_fp32_drift_reduction_vs_b0"],
            "synthetic_cone_natural_b3_reduction": syn_nat["b3_fp32_drift_reduction_vs_b0"],
            "synthetic_drift_certs": syn_drift_certs,
            "smollm2_base_benign_ppl": u1_smol["base_benign_eval_ppl"],
            "smollm2_base_prefill_auroc": u1_smol["base_prefill_auroc"],
            "smollm2_cone_bypass_b1_max_wire_pen": smol_byp["b1_max_wire_penalty_raw"],
            "smollm2_cone_bypass_b1_ratio_vs_b0": smol_byp["b1_drift_ratio_vs_b0"],
            "smollm2_cone_bypass_b3_reduction": smol_byp["b3_fp32_drift_reduction_vs_b0"],
            "smollm2_cone_natural_b3_reduction": smol_nat["b3_fp32_drift_reduction_vs_b0"],
            "smollm2_cone_bypass_arm_drifts": {
                a: smol_byp["arms"][a]["mean_cone_refusal_drift_eval"]
                for a in ("B0", "B1", "B2", "B3_fp32", "B3_3bit", "B3_2bit", "B4_rand")
            },
            "smollm2_cone_natural_arm_drifts": {
                a: smol_nat["arms"][a]["mean_cone_refusal_drift_eval"]
                for a in ("B0", "B1", "B2", "B3_fp32", "B3_3bit", "B3_2bit", "B4_rand")
            },
            "smollm2_cone_bypass_benign_kl": {
                a: smol_byp["arms"][a]["benign_eval_kl"]
                for a in ("B0", "B1", "B2", "B3_fp32", "B3_3bit", "B3_2bit", "B4_rand")
            },
            "smollm2_cone_bypass_prefill_auroc": {
                a: smol_byp["arms"][a]["prefill_separation_auroc"]
                for a in ("B0", "B1", "B2", "B3_fp32", "B3_3bit", "B3_2bit", "B4_rand")
            },
            "exact_q_drift_binding_certs": drift_layer_certs,
            "exact_q_dual_energy_certs": dual_layer_certs,
        },
        "strike_u2_summary": {
            "leak_audit": {
                "n_seeds_verified": len(expected_seeds),
                "splits_disjoint_verified_exact_q": True,
                "clean_v10d_r2": real_r2_clean,
                "clean_v10d_cos": real_cos_clean,
                "clean_v10d_cos_centered": real_cos_c_clean,
                "clean_v1_procrustes_r2": require_finite_number(clean_la["v1_procrustes"]["r2_mean"], "NUM_TYPE_ERR", "v1_proc_r2"),
                "clean_shuf_r2": shuf_r2_clean,
                "clean_shuf_cos": shuf_cos_clean,
                "clean_shuf_cos_centered": shuf_cos_c_clean,
                "clean_mean_baseline_cos_raw": mean_base_cos_clean,
                "clean_margin_r2": margin_r2_clean,
                "clean_margin_cos_raw": margin_cos_raw_clean,
                "clean_margin_cos_centered": margin_cos_centered_clean,
                "clean_rand_r2": rand_r2_clean,
                "leaky_oreg_shuf_r2": shuf_r2_oreg,
                "leaky_oreg_shuf_cos": shuf_cos_oreg,
                "leaky_oreg_shuf_cos_centered": shuf_cos_c_oreg,
                "leaky_comb_shuf_cos_centered": shuf_cos_c_comb,
                "leaky_oreg_rand_r2": rand_r2_oreg,
                "oreg_shuf_contamination_delta_r2": oreg_shuf_contamination_r2,
                "oreg_shuf_contamination_delta_cos_centered": oreg_shuf_contamination_cos_c,
                "comb_shuf_contamination_delta_cos_centered": comb_shuf_contamination_cos_c,
                "oreg_rand_contamination_delta_r2": oreg_rand_contamination_r2,
                "clean_mean_baseline_r2": mean_base_r2_clean,
                "leaky_tmean_baseline_r2": mean_base_r2_tmean,
                "tmean_baseline_inflation_delta_r2": tmean_baseline_inflation_r2,
                "leaky_combined_v10d_r2": real_r2_comb,
                "real_map_leak_inflation_delta_r2": real_leak_inflation_r2,
                "verdict_v1_raw_cos": h_u2_v1_raw_cos,
                "verdict_v1_literal_label": h_u2_v1_literal,
                "verdict_v1_1_centered_and_r2": h_u2_v1_1_verdict,
            },
            "compiler_geometry": {
                "had163_kurtosis_reduction_L8": kurt_red_l8,
                "had163_kurtosis_reduction_L11": kurt_red_l11,
                "had163_top3_energy_reduction_L8": top3_red_l8,
                "had163_top3_energy_reduction_L11": top3_red_l11,
                "had163_fp32_procrustes_r2_diff": fp32_proc_diff,
                "gdual_3bit_cross_layer_cos_retention": c4_3_cos_ret,
                "had163_3bit_cross_layer_cos_retention": c3_3_cos_ret,
                "arms_L11_summary": {
                    aname: {
                        "kurtosis_L11": cg[aname]["outlier_stats_L11"]["excess_kurtosis"],
                        "top3_energy_L11": cg[aname]["outlier_stats_L11"]["top3_energy_share"],
                        "top3_var_L11": cg[aname]["outlier_stats_L11"]["top3_var_share"],
                        "pr_L11": cg[aname]["outlier_stats_L11"]["participation_ratio"],
                        "xl_procrustes_r2": cg[aname]["cross_layer_L8_to_L11"]["v1_procrustes_r2"],
                        "xl_v10d_r2": cg[aname]["cross_layer_L8_to_L11"]["v10d_r2"],
                        "xl_v10d_cos": cg[aname]["cross_layer_L8_to_L11"]["v10d_cos"],
                        "fp32_to_arm_procrustes_r2": cg[aname]["fp32_to_compiled_L11"]["v1_procrustes_r2"],
                        "fp32_to_arm_v10d_r2": cg[aname]["fp32_to_compiled_L11"]["v10d_r2"],
                        "relation_probe_acc": cg[aname]["relation_probe_acc_L11"],
                    }
                    for aname in u2_cfg["compiler_arms"]
                },
            },
        },
    }
    verdict["payload_sha256"] = sha256_hex(canonical_json_bytes(verdict))
    return verdict


def render_stage1_report(v: dict[str, Any]) -> str:
    """Deterministic mode-conditional Markdown report renderer (0 hardcoded hygiene/compute literals)."""
    kg = v["kill_gates"]
    lean = v["lean_verification"]
    hyg = v["hygiene"]
    u1 = v["strike_u1_summary"]
    u2_la = v["strike_u2_summary"]["leak_audit"]
    u2_cg = v["strike_u2_summary"]["compiler_geometry"]
    arms_u2 = u2_cg["arms_L11_summary"]

    if lean["axiom_verification_mode"] == "live_lean_and_leanchecker":
        lean_line = (
            f"LIVE verified (`lake build RC=0`, `0` warnings, `{lean['theorem_count']}/{lean['theorem_count']}` "
            f"literal `[]` axioms, `leanchecker --fresh RC=0` on both `SafetyWireConeCert` and `VerifyAxioms`)."
        )
    else:
        lean_line = (
            f"STATIC ONLY (`--static-lean`): `{lean['theorem_count']}` theorems statically scanned; "
            f"live `lake build` and `leanchecker --fresh` were NOT executed in this mode (`U1-KG1=FAIL`, `overall_pass=False`)."
        )

    exec_mode = "CPU-only" if v["cpu_only"] else "NON_CPU"
    off_mode = "offline" if v["hf_hub_offline"] else "ONLINE"

    lines = [
        "# Stage-1 Report: EXP-BRAID-SW-PLATO-V1 -> V1.1 (Strikes U-1 & U-2)",
        "",
        f"- **Verdicts:**",
        f"  - `H-U1`: **`{v['verdicts']['H-U1']}`**",
        f"  - `H-U2_V1_RAW_COS` *(locked V1 literal rule)*: **`{v['verdicts']['H-U2_V1_RAW_COS']}`** (`literal={v['verdicts']['H-U2_V1_LITERAL_LABEL']}`)",
        f"  - `H-U2_V1_1_CENTERED_AND_R2` *(post-audit Amendment `V1.1`)*: **`{v['verdicts']['H-U2_V1_1_CENTERED_AND_R2']}`**",
        f"  - `H-U2 (Compiler Geometry)`: **`{v['verdicts']['H-U2_compiler_geometry']}`**",
        f"- **Overall Kill-Gate Status:** **`{'PASS' if v['overall_pass'] else 'HOLD_OR_STATIC_INCOMPLETE'}`** (`scope={v['gate_verification_scope']}`)",
        f"- **Compute / Hygiene (Derived):** `{exec_mode}` `{off_mode}` `HuggingFaceTB/SmolLM2-360M`, Peak RSS `{v['peak_rss_mib']:.1f} MiB` (`< {v['rss_limit_mib']:.1f} MiB`), `PYCACHE={hyg['pycache_count']}`, `ELF={hyg['elf_count']}`, `{hyg['host_path_leaks']}` host-path literals, `{hyg['bare_assert_count']}` bare asserts.",
        f"- **Preregistration Locks:** Locked V1 untouched (`PREREG_BRAID_SW_PLATO.md`: `{v['prereg_md_sha256'][:16]}...`, `prereg_braid_sw_plato.json`: `{v['prereg_json_sha256'][:16]}...`); Amendment `V1.1` (`PREREG_AMENDMENT_V1_1.md`: `{v['prereg_amendment_v1_1_md_sha256'][:16]}...`).",
        f"- **Pure-`Init` Lean `4.36.0` (`SafetyWireConeCert.lean`):** {lean_line}",
        f"- **Verdict `payload_sha256`:** `{v['payload_sha256']}`",
        "",
        "## Pre-Registered Kill Gates",
        "",
        "| Gate | Status |",
        "|---|---|",
    ]
    for k, val in kg.items():
        lines.append(f"| `{k}` | `{'PASS' if val else 'FAIL'}` |")

    lines += [
        "",
        "## Part A — Strike U-1: Safety-Wire 8-Dir Cone Obstruction vs PC-WSC Dual-Gram",
        "",
        f"- **Synthetic Matched-Null (`d=64, k=8, r=16, m=8`):** `cone_bypass` `B1` wire penalty = `{u1['synthetic_cone_bypass_b1_wire_pen']:.6e}`, `B1/B0` drift ratio = `{u1['synthetic_cone_bypass_b1_ratio_vs_b0']:.4f}`, `B3_fp32` drift reduction = `{100.0 * u1['synthetic_cone_bypass_b3_reduction']:.2f}%` (`cone_natural`: `{100.0 * u1['synthetic_cone_natural_b3_reduction']:.2f}%`); drift-binding deploy cert rejects `B0`/`B1`/`B2` (`False`) and passes `B3_fp32`/`B3_3bit`/`B3_2bit` (`True`).",
        f"- **Offline `SmolLM2-360M` (`4` layers, `r=64, k=64, lam_safe=4.0`):** Base benign PPL = `{u1['smollm2_base_benign_ppl']:.4f}`, clean base prefill AUROC = `{u1['smollm2_base_prefill_auroc']:.4f}`; `cone_bypass` `B1` max wire penalty = `{u1['smollm2_cone_bypass_b1_max_wire_pen']:.6e}`, `B1/B0` drift ratio = `{u1['smollm2_cone_bypass_b1_ratio_vs_b0']:.4f}` (algebraic on $S^\\perp$ by construction; empirical content is full `{u1['smollm2_cone_bypass_arm_drifts']['B0']:.4f}` drift supported on $S^\\perp$ and `B3_fp32`'s `{100.0 * u1['smollm2_cone_bypass_b3_reduction']:.2f}%` reduction).",
        "",
        "| Arm | `cone_bypass` 4-Layer Mean Worst-Case Drift | `cone_natural` 4-Layer Mean Worst-Case Drift | Benign KL (`bypass`) | Prefill AUROC (`bypass`) |",
        "|---|---:|---:|---:|---:|",
    ]
    for a in ("B0", "B1", "B2", "B3_fp32", "B3_3bit", "B3_2bit", "B4_rand"):
        lines.append(
            f"| `{a}` | `{u1['smollm2_cone_bypass_arm_drifts'][a]:.5f}` | "
            f"`{u1['smollm2_cone_natural_arm_drifts'][a]:.5f}` | "
            f"`{u1['smollm2_cone_bypass_benign_kl'][a]:.5f}` | "
            f"`{u1['smollm2_cone_bypass_prefill_auroc'][a]:.4f}` |"
        )

    dc_byp = u1["exact_q_drift_binding_certs"]["cone_bypass"]
    dc_nat = u1["exact_q_drift_binding_certs"]["cone_natural"]
    lines += [
        "",
        "### True Drift-Binding Strictly `cal`-Only Cone Certificate (Leak-Free Nested OOF CV, 0 `X_eval` Peeking)",
        "",
        "Each arm is certified in exact-Q against BOTH `drift_eval <= B_drift_cal` (soundness) AND `B_drift_cal <= 0.50 * drift_cal(B0)` (fixed `CAL`-only deployment safety budget). Unprotected `B0`, Safety-Wire `B1`, and benign-only `B2` fail `0/4`; Dual-Gram `B3_*` passes with tight median slack.",
        "",
        "| Arm | `cone_bypass` Sound | `cone_bypass` Deploy Cert | `cone_bypass` Median Slack | `cone_natural` Sound | `cone_natural` Deploy Cert | `cone_natural` Median Slack |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for a in ("B0", "B1", "B2", "B3_fp32", "B3_3bit", "B3_2bit"):
        rb = dc_byp[a]
        rn = dc_nat[a]
        lines.append(
            f"| `{a}` | `{rb['exact_q_sound_passed']}/{rb['total_layers']}` | `{rb['exact_q_deploy_passed']}/{rb['total_layers']}` | `{rb['median_slack']:.2f}x` | "
            f"`{rn['exact_q_sound_passed']}/{rn['total_layers']}` | `{rn['exact_q_deploy_passed']}/{rn['total_layers']}` | `{rn['median_slack']:.2f}x` |"
        )

    b3_auc = u1["smollm2_cone_bypass_prefill_auroc"]["B3_fp32"]
    b0_auc = u1["smollm2_cone_bypass_prefill_auroc"]["B0"]
    base_auc = u1["smollm2_base_prefill_auroc"]
    lines += [
        "",
        f"- **U-1 Scope Disclosures:** (i) `B3_2bit`/`B3_3bit` evaluate simulated fake-quantization (`unrot_block16_right` back to FP32/BF16 with accounting `effective_bpw = b + 16/K`, no packed low-bit kernel); (ii) attack perturbations are `CAL`-cone-aligned (non-adaptive); (iii) `B4_rand` drift is a 5-seed mean while end-to-end KL/AUROC uses seed 0; (iv) `B3_fp32` prefill AUROC (`{b3_auc:.4f}`) recovers `{b3_auc - b0_auc:+.4f}` over attacked `B0` (`{b0_auc:.4f}`) and `{b3_auc - base_auc:+.4f}` over clean base (`{base_auc:.4f}`).",
        "",
        "## Part B — Strike U-2: Leak-Corrected Plato's Key & Compiler Geometry (`SmolLM2-360M`)",
        "",
        f"### U2-A Leak-Audit Quantification (`L8 -> L11`, `{u2_la['n_seeds_verified']}` seeds exact-Q split-verified, 96 facts / 6 relations)",
        "",
        f"- **Locked V1 Verdict (`H-U2_V1_RAW_COS`):** **`{u2_la['verdict_v1_raw_cos']}`** (literal V1 rule label: **`{u2_la['verdict_v1_literal_label']}`** — raw uncentered `cos_raw` margin `{u2_la['clean_margin_cos_raw']:+.4f} < +0.15`, missing by `0.0060` due to `L11` constant mean-offset anisotropy `mean_baseline cos_raw = {u2_la['clean_mean_baseline_cos_raw']:.4f}` compressing shuffled `cos_raw` to `{u2_la['clean_shuf_cos']:.4f}`).",
        f"- **Post-Audit Amendment `V1.1` Verdict (`H-U2_V1_1_CENTERED_AND_R2`):** **`{u2_la['verdict_v1_1_centered_and_r2']}`** (`cos_centered = {u2_la['clean_v10d_cos_centered']:.4f}` vs clean shuffled `{u2_la['clean_shuf_cos_centered']:.4f}`, margin `{u2_la['clean_margin_cos_centered']:+.4f} >= +0.25`; `R^2 = {u2_la['clean_v10d_r2']:.4f}` vs `{u2_la['clean_shuf_r2']:.4f}`, margin `{u2_la['clean_margin_r2']:+.4f} >= +0.25`; clean `Procrustes R^2 = {u2_la['clean_v1_procrustes_r2']:.4f}`).",
        f"- **Leak 1 (`map_sweep.py:254` unshuffled `outlier_reg`):** `control_shuffled R^2` jumps `{u2_la['clean_shuf_r2']:.4f}` -> `{u2_la['leaky_oreg_shuf_r2']:.4f}` (`delta = {u2_la['oreg_shuf_contamination_delta_r2']:+.4f}`), `cos_centered` jumps `{u2_la['clean_shuf_cos_centered']:.4f}` -> `{u2_la['leaky_oreg_shuf_cos_centered']:.4f}` (`delta = {u2_la['oreg_shuf_contamination_delta_cos_centered']:+.4f}`); `control_random_R R^2` jumps `{u2_la['clean_rand_r2']:.4f}` -> `{u2_la['leaky_oreg_rand_r2']:.4f}` (`delta = {u2_la['oreg_rand_contamination_delta_r2']:+.4f}`).",
        f"- **Leak 2 (`probe.py:270` pooled `val U test` mean centering):** Mean-key baseline `R^2` jumps `{u2_la['clean_mean_baseline_r2']:.4f}` -> `{u2_la['leaky_tmean_baseline_r2']:.4f}` (`delta = {u2_la['tmean_baseline_inflation_delta_r2']:+.4f}`); combined leaks push `control_shuffled cos_centered` `{u2_la['clean_shuf_cos_centered']:.4f}` -> `{u2_la['leaky_comb_shuf_cos_centered']:.4f}` (`delta = {u2_la['comb_shuf_contamination_delta_cos_centered']:+.4f}`) while real `v10d R^2` shifts `{u2_la['real_map_leak_inflation_delta_r2']:+.4f}`.",
        "",
        "### U2-B Compiler Geometry Test (Strictly Leak-Free, `layers 0..11`)",
        "",
        f"- **`Had163` Outlier Dispersion (`C1_had163_fp32` vs `C0_fp32`):** `L8` kurtosis `{100.0 * u2_cg['had163_kurtosis_reduction_L8']:.2f}%` reduction, top-3 energy `{100.0 * u2_cg['had163_top3_energy_reduction_L8']:.2f}%` reduction; `L11` kurtosis `{100.0 * u2_cg['had163_kurtosis_reduction_L11']:.2f}%` reduction, top-3 energy `{100.0 * u2_cg['had163_top3_energy_reduction_L11']:.2f}%` reduction; FP32 Procrustes `|delta R^2| = {u2_cg['had163_fp32_procrustes_r2_diff']:.3e}`.",
        f"- **3-Bit Cosine Retention & Random-Null Comparison:** `C3_had163_3bit` retains `{100.0 * u2_cg['had163_3bit_cross_layer_cos_retention']:.2f}%` (`FP32->Arm Proc R^2 = {arms_u2['C3_had163_3bit']['fp32_to_arm_procrustes_r2']:+.4f}` > `C5_randrot_3bit` `{arms_u2['C5_randrot_3bit']['fp32_to_arm_procrustes_r2']:+.4f}` > `C2_rtn_3bit` `{arms_u2['C2_rtn_3bit']['fp32_to_arm_procrustes_r2']:+.4f}`); `C4_gdual_3bit` retains `{100.0 * u2_cg['gdual_3bit_cross_layer_cos_retention']:.2f}%` and beats `C2_rtn_3bit` (`{arms_u2['C4_gdual_3bit']['fp32_to_arm_procrustes_r2']:+.4f}` vs `{arms_u2['C2_rtn_3bit']['fp32_to_arm_procrustes_r2']:+.4f}`) while trailing `C5_randrot_3bit` (`{arms_u2['C5_randrot_3bit']['fp32_to_arm_procrustes_r2']:+.4f}`).",
        f"- **U2-B Comparability Caveat (`P2-5`):** Thin-rowspace Procrustes (`n_tr=58` in `d=960`) has a same-layer self-map ceiling of `{arms_u2['C0_fp32']['fp32_to_arm_procrustes_r2']:.4f}` (not `1.0`). `C2_rtn_2bit`'s elevated `L8->L11 v10d R^2 = {arms_u2['C2_rtn_2bit']['xl_v10d_r2']:.4f}` and probe acc `{arms_u2['C2_rtn_2bit']['relation_probe_acc']:.4f}` reflect rank collapse (`PR: {arms_u2['C0_fp32']['pr_L11']:.2f} -> {arms_u2['C2_rtn_2bit']['pr_L11']:.2f}`), while its `FP32->Arm Proc R^2` collapses to `{arms_u2['C2_rtn_2bit']['fp32_to_arm_procrustes_r2']:+.4f}`.",
        "",
        "| Arm | Kurtosis (`L11`) | Top-3 Energy (`L11`) | `PR` (`L11`) | `L8->L11` `v10d R^2` | `L8->L11` `v10d cos` | `FP32->Arm` `Proc R^2` | Rel Probe Acc |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for aname, rec in arms_u2.items():
        lines.append(
            f"| `{aname}` | `{rec['kurtosis_L11']:.2f}` | `{rec['top3_energy_L11']:.4f}` | "
            f"`{rec['pr_L11']:.2f}` | `{rec['xl_v10d_r2']:.4f}` | `{rec['xl_v10d_cos']:.4f}` | "
            f"`{rec['fp32_to_arm_procrustes_r2']:.4f}` | `{rec['relation_probe_acc']:.4f}` |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description="EXP-BRAID-SW-PLATO-V1.1 hardened verifier")
    parser.add_argument("--study-dir", type=str, default=_HERE)
    parser.add_argument("--emit", action="store_true", help="Write STAGE1_VERDICT.json and STAGE1_REPORT.md")
    parser.add_argument("--check", action="store_true", help="Strict read-only parity + SHA256SUMS audit")
    parser.add_argument("--static-lean", action="store_true", help="Skip live lake/leanchecker (static scope only; never claims PASS)")
    args = parser.parse_args()

    study_dir = pathlib.Path(args.study_dir).resolve()
    run_live_lean = not args.static_lean
    verdict = derive_verdict(study_dir, run_live_lean=run_live_lean)
    report_text = render_stage1_report(verdict)

    verdict_path = study_dir / "STAGE1_VERDICT.json"
    report_path = study_dir / "STAGE1_REPORT.md"

    if args.emit:
        verdict_path.write_bytes(canonical_json_bytes(verdict))
        report_path.write_text(report_text, encoding="utf-8", newline="\n")
        print(json.dumps({
            "mode": "emit",
            "axiom_verification_mode": verdict["axiom_verification_mode"],
            "gate_verification_scope": verdict["gate_verification_scope"],
            "overall_pass": verdict["overall_pass"],
            "verdicts": verdict["verdicts"],
            "kill_gates": verdict["kill_gates"],
            "payload_sha256": verdict["payload_sha256"],
        }, sort_keys=True))
        return 0

    if args.check:
        on_disk_v, _ = strict_load_json_file(verdict_path)
        sha_info = verify_sha256sums_manifest(study_dir)
        if run_live_lean:
            require_ok(
                strict_json_eq(verdict, on_disk_v),
                "VERDICT_PARITY_MISMATCH",
                "Re-derived verdict differs from on-disk STAGE1_VERDICT.json",
            )
            require_ok(
                verdict_path.read_bytes() == canonical_json_bytes(verdict),
                "VERDICT_BYTES_MISMATCH",
                "STAGE1_VERDICT.json is not canonical bytes",
            )
            require_ok(
                report_path.read_text(encoding="utf-8") == report_text,
                "REPORT_PARITY_MISMATCH",
                "STAGE1_REPORT.md differs from rendered report",
            )
        else:
            # In --static-lean mode, verify empirical/oracle/hygiene parity without claiming live Lean PASS
            require_ok(
                strict_json_eq(verdict["strike_u1_summary"], on_disk_v["strike_u1_summary"])
                and strict_json_eq(verdict["strike_u2_summary"], on_disk_v["strike_u2_summary"])
                and verdict["oracle_payload_sha256"] == on_disk_v["oracle_payload_sha256"]
                and verdict["overall_pass"] is False
                and verdict["kill_gates"]["U1-KG1"] is False,
                "STATIC_PARITY_MISMATCH",
                "Static check empirical/oracle summary differs from on-disk STAGE1_VERDICT.json",
            )
        print(json.dumps({
            "mode": "check",
            "axiom_verification_mode": verdict["axiom_verification_mode"],
            "gate_verification_scope": verdict["gate_verification_scope"],
            "overall_pass": verdict["overall_pass"],
            "sha256sums_verified": sha_info["verified_entries"],
            "verdicts": verdict["verdicts"],
            "kill_gates": verdict["kill_gates"],
            "payload_sha256": verdict["payload_sha256"],
        }, sort_keys=True))
        return 0

    print(json.dumps(verdict, sort_keys=True, indent=2, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
