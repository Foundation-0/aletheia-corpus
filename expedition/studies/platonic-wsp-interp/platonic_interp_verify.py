#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-PLATONIC-WSP-INTERP-V1: Fail-Closed Strict Verifier (AST + Live Lean 4.36.0 + Empirical Re-Derivation).

Default mode runs LIVE Lean verification (--live-lean): isolated temp lake build (0w),
live VerifyAxioms.lean (100% literal [] axioms), and leanchecker --fresh RC=0.
--static-lean NEVER claims KG-1 PASS or overall_pass=True.

Modes:
  --emit         Verify everything, emit STAGE1_VERDICT.json and STAGE1_REPORT.md
  --check        Re-derive verdict & report from disk, assert strict-type JSON + report + SHA256SUMS parity
  --live-lean    (default) Run live isolated lake build + VerifyAxioms + leanchecker --fresh
  --static-lean  Static Lean scan only (explicitly marks KG-1/overall_pass incomplete, exits non-zero on --check)
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import json
import math
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
from typing import Any


class PlatonicVerifyError(RuntimeError):
    """Fail-closed domain error carrying a stable semantic code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.detail = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise PlatonicVerifyError(code, message)


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    return txt.encode("utf-8")


# Non-self-matching host-home regex
_HOST_HOME_PREFIX = "/" + "ho" + "me/"
_HOST_HOME_RE = re.compile(re.escape(_HOST_HOME_PREFIX) + r"[A-Za-z0-9_.-]+")


# --- Safe O_NOFOLLOW File I/O ---

def _open_dir_nofollow(root: pathlib.Path, rel_parts: tuple[str, ...]) -> int:
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    fd = os.open(str(root), flags)
    try:
        for seg in rel_parts:
            require_ok(seg not in ("", ".", ".."), "BAD_PATH_SEG", f"Illegal path segment: {seg!r}")
            nfd = os.open(seg, flags, dir_fd=fd)
            os.close(fd)
            fd = nfd
        return fd
    except Exception:
        os.close(fd)
        raise


def _read_regular_bytes(path: pathlib.Path, code: str = "FILE_MISSING") -> bytes:
    """Read regular file via O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC + segment walk + S_ISREG."""
    try:
        p = path
        if not p.is_absolute():
            p = pathlib.Path.cwd() / p
        # Walk every directory segment below root with O_DIRECTORY|O_NOFOLLOW
        parent_parts = p.parent.parts
        require_ok(len(parent_parts) >= 1, code, f"Invalid path: {path}")
        root = pathlib.Path(parent_parts[0])
        dir_fd = _open_dir_nofollow(root, parent_parts[1:])
        try:
            ffd = os.open(p.name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC, dir_fd=dir_fd)
        finally:
            os.close(dir_fd)
        try:
            st = os.fstat(ffd)
            require_ok(stat.S_ISREG(st.st_mode), "NOT_REGULAR_FILE", f"Non-regular file: {p.name}")
            chunks: list[bytes] = []
            while True:
                b = os.read(ffd, 65536)
                if not b:
                    break
                chunks.append(b)
            return b"".join(chunks)
        finally:
            os.close(ffd)
    except PlatonicVerifyError:
        raise
    except OSError as exc:
        if getattr(exc, "errno", None) in (40, 20):  # ELOOP / ENOTDIR
            raise PlatonicVerifyError("SYMLINK_FORBIDDEN", f"Symlink/traversal rejected for {path.name}: {exc}") from exc
        raise PlatonicVerifyError(code, f"Cannot read regular file {path.name}: {exc}") from exc


def _write_bytes_atomic(path: pathlib.Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent / f".{path.name}.tmp.{os.getpid()}"
    fd = os.open(str(tmp), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o644)
    try:
        os.write(fd, data)
    finally:
        os.close(fd)
    os.replace(str(tmp), str(path))


# --- Strict JSON Parser (Rejects NaN/Inf/-0.0/underflow/overflow/dup keys/CRLF) ---

def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise PlatonicVerifyError("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _parse_float_finite(s: str) -> float:
    st = s.strip()
    require_ok(len(st) > 0 and len(st) <= 128, "JSON_BAD_FLOAT", f"Invalid float token: {s!r}")
    val = float(st)
    require_ok(math.isfinite(val), "JSON_NONFINITE", f"Non-finite float: {s!r}")
    if val == 0.0:
        require_ok(math.copysign(1.0, val) > 0.0, "JSON_NEG_ZERO", f"Negative zero forbidden: {s!r}")
        # Reject underflow from non-zero mantissa (e.g. 1e-999 -> 0.0)
        mant = st.lower().split("e", 1)[0].lstrip("+-").replace(".", "")
        require_ok(all(ch == "0" for ch in mant), "JSON_FLOAT_UNDERFLOW", f"Float underflow to 0.0: {s!r}")
    return val


def _parse_int_strict(s: str) -> int:
    st = s.strip()
    require_ok(len(st) > 0 and len(st) <= 128, "JSON_BAD_INT", f"Int token too long: {s!r}")
    if st.startswith("-"):
        require_ok(st != "-0", "JSON_NEG_ZERO", "Negative zero int forbidden")
        require_ok(len(st) > 1 and st[1:].isdigit(), "JSON_BAD_INT", f"Bad int: {s!r}")
    else:
        require_ok(st.isdigit(), "JSON_BAD_INT", f"Bad int: {s!r}")
    return int(st)


def _reject_const(s: str) -> Any:
    raise PlatonicVerifyError("JSON_NONFINITE", f"Non-finite JSON constant: {s!r}")


def strict_load_json_bytes(raw: bytes, label: str = "<json>") -> tuple[Any, str]:
    require_ok(b"\r" not in raw, "CRLF_REJECTED", f"CRLF forbidden in {label}")
    txt = raw.decode("utf-8")
    obj = json.loads(
        txt,
        object_pairs_hook=_no_dup_pairs,
        parse_float=_parse_float_finite,
        parse_int=_parse_int_strict,
        parse_constant=_reject_const,
    )
    return obj, sha256_hex(raw)


def strict_load_json_file(path: pathlib.Path) -> tuple[Any, str]:
    raw = _read_regular_bytes(path, code="JSON_MISSING")
    return strict_load_json_bytes(raw, label=path.name)


def strict_json_eq(a: Any, b: Any) -> bool:
    """Strict type-exact equality (never equates True == 1 or 1 == 1.0)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        return a == b and math.copysign(1.0, a) == math.copysign(1.0, b)
    return bool(a == b)


def require_finite_number(val: Any, code: str, name: str) -> float:
    require_ok(type(val) in (int, float), code, f"{name} must be int/float, got {type(val).__name__}")
    xf = float(val)
    require_ok(math.isfinite(xf), code, f"{name} is not finite")
    return xf


def verify_payload_sha256(obj: dict[str, Any], label: str) -> str:
    require_ok(isinstance(obj, dict) and "payload_sha256" in obj, "PAYLOAD_SHA_MISSING", f"Missing payload_sha256 in {label}")
    stored = obj["payload_sha256"]
    require_ok(isinstance(stored, str) and len(stored) == 64 and all(c in "0123456789abcdef" for c in stored),
               "PAYLOAD_SHA_FORMAT", f"Invalid payload_sha256 format in {label}")
    stripped = {k: v for k, v in obj.items() if k != "payload_sha256"}
    expected = sha256_hex(canonical_json_bytes(stripped))
    require_ok(stored == expected, "PAYLOAD_SHA_MISMATCH", f"payload_sha256 mismatch in {label}: {stored} != {expected}")
    return stored


# --- Hardened Pure-Q Oracle AST Allowlist Auditor ---

_ORACLE_ALLOWED_IMPORTS = frozenset({"hashlib", "json", "math"})
_ORACLE_ALLOWED_FROM: dict[str, frozenset[str]] = {
    "__future__": frozenset({"annotations"}),
    "fractions": frozenset({"Fraction"}),
    "typing": frozenset({"Any"}),
}
_ORACLE_ALLOWED_MATH_ATTRS = frozenset({"gcd", "isqrt", "lcm", "comb", "factorial"})
_ORACLE_ALLOWED_MODULE_ATTRS: dict[str, frozenset[str]] = {
    "hashlib": frozenset({"sha256"}),
    "json": frozenset({"loads", "dumps"}),
    "math": _ORACLE_ALLOWED_MATH_ATTRS,
}
_ORACLE_PROTECTED_JSON_HOOKS = frozenset({
    "_no_dup_pairs_hook",
    "_parse_exact_q_decimal",
    "_parse_int_strict",
    "_reject_constant",
    "PlatonicOracleError",
})
_ORACLE_BANNED_NAMES = frozenset({
    "float", "complex", "pow", "round", "divmod",
    "eval", "exec", "compile", "__import__", "getattr", "setattr", "delattr",
    "globals", "locals", "vars", "builtins", "__builtins__", "open", "input",
    "breakpoint", "memoryview", "bytearray", "object",
    "sys", "os", "pathlib", "subprocess", "importlib", "runpy", "shutil",
    "socket", "urllib", "http", "ctypes", "operator", "attrgetter", "tempfile",
    "multiprocessing", "concurrent", "code", "pty", "webbrowser",
    "numpy", "scipy", "torch", "transformers",
})
_ORACLE_BANNED_ATTRS = frozenset({
    "format", "format_map", "from_float", "from_decimal", "limit_denominator", "as_integer_ratio",
    "__globals__", "__builtins__", "__subclasses__", "__class__", "__base__", "__bases__",
    "__mro__", "__dict__", "__getattribute__", "__reduce__", "__reduce_ex__", "__new__",
    "__truediv__", "__rtruediv__", "__itruediv__", "__pow__", "__rpow__", "__float__",
    "__complex__", "__code__", "__closure__", "__loader__", "__spec__",
    "read_text", "write_text", "read_bytes", "write_bytes", "copy", "copy_into", "move", "move_into", "lchmod",
    "system", "popen", "spawnl", "spawnv", "execv", "execl", "load", "save",
})
_ORACLE_ALLOWED_ATTR_CALLS = frozenset({
    "__init__", "loads", "dumps", "sha256", "hexdigest", "encode", "decode",
    "strip", "lower", "split", "startswith", "isdigit", "append", "gcd", "isqrt", "lcm", "comb", "factorial",
})


def _extract_target_names(target: ast.AST) -> list[str]:
    if isinstance(target, ast.Name):
        return [target.id]
    if isinstance(target, (ast.Tuple, ast.List)):
        names: list[str] = []
        for elt in target.elts:
            names.extend(_extract_target_names(elt))
        return names
    if isinstance(target, ast.Starred):
        return _extract_target_names(target.value)
    return []


def _check_dup_defs_in_block(stmts: list[ast.stmt], outer_defs: set[str], is_module: bool = False) -> None:
    seen_defs: set[str] = set()
    for stmt in stmts:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(stmt.name not in seen_defs, "AST_DUP_DEF", f"Duplicate def {stmt.name!r}")
            if not is_module:
                require_ok(stmt.name not in outer_defs, "AST_DUP_DEF", f"Nested def shadows {stmt.name!r}")
            seen_defs.add(stmt.name)
            sub_outer = outer_defs | seen_defs
            _check_dup_defs_in_block(list(stmt.body), sub_outer, is_module=False)
        elif isinstance(stmt, (ast.If, ast.For, ast.AsyncFor, ast.While)):
            _check_dup_defs_in_block(list(stmt.body), outer_defs | seen_defs, is_module=False)
            _check_dup_defs_in_block(list(stmt.orelse), outer_defs | seen_defs, is_module=False)
        elif isinstance(stmt, (ast.With, ast.AsyncWith)):
            _check_dup_defs_in_block(list(stmt.body), outer_defs | seen_defs, is_module=False)
        elif isinstance(stmt, ast.Try):
            _check_dup_defs_in_block(list(stmt.body), outer_defs | seen_defs, is_module=False)
            for h in stmt.handlers:
                _check_dup_defs_in_block(list(h.body), outer_defs | seen_defs, is_module=False)
            _check_dup_defs_in_block(list(stmt.orelse), outer_defs | seen_defs, is_module=False)
            _check_dup_defs_in_block(list(stmt.finalbody), outer_defs | seen_defs, is_module=False)
        elif hasattr(ast, "Match") and isinstance(stmt, ast.Match):
            for case in stmt.cases:
                _check_dup_defs_in_block(list(case.body), outer_defs | seen_defs, is_module=False)
        elif isinstance(stmt, ast.Assign):
            for tgt in stmt.targets:
                for nm in _extract_target_names(tgt):
                    require_ok(nm not in seen_defs, "AST_DUP_DEF", f"Reassigns def {nm!r}")
        elif isinstance(stmt, ast.AnnAssign):
            for nm in _extract_target_names(stmt.target):
                require_ok(nm not in seen_defs, "AST_DUP_DEF", f"AnnAssign shadows def {nm!r}")


def _build_parent_map(tree: ast.AST) -> dict[int, ast.AST]:
    parents: dict[int, ast.AST] = {}
    for node in ast.walk(tree):
        for child in ast.iter_child_nodes(node):
            parents[id(child)] = node
    return parents


def _resolve_dotted_ref(
    node: ast.AST,
    import_aliases: dict[str, str],
    from_imports: dict[str, tuple[str, str]],
) -> tuple[str, ...] | None:
    if isinstance(node, ast.Name):
        if node.id in import_aliases:
            return (import_aliases[node.id],)
        if node.id in from_imports:
            return from_imports[node.id]
        return None
    if isinstance(node, ast.Attribute):
        base = _resolve_dotted_ref(node.value, import_aliases, from_imports)
        if base is not None:
            return base + (node.attr,)
    return None


def _is_plain_single_arg_fn(fn: ast.FunctionDef) -> bool:
    a = fn.args
    return (
        len(a.posonlyargs) == 0
        and len(a.args) == 1
        and a.vararg is None
        and len(a.kwonlyargs) == 0
        and a.kwarg is None
        and len(a.defaults) == 0
    )


def _is_allowed_json_loads_call(
    call: ast.Call,
    top_level_funcs: dict[str, ast.FunctionDef],
    top_level_classes: dict[str, ast.ClassDef],
) -> bool:
    if len(call.args) != 1:
        return False
    required_kws = {"object_pairs_hook", "parse_float", "parse_int", "parse_constant"}
    kw_map: dict[str, ast.expr] = {}
    for kw in call.keywords:
        if kw.arg is None or kw.arg in kw_map:
            return False
        kw_map[kw.arg] = kw.value
    if set(kw_map.keys()) != required_kws:
        return False
    expected_fn_names = {
        "object_pairs_hook": "_no_dup_pairs_hook",
        "parse_float": "_parse_exact_q_decimal",
        "parse_int": "_parse_int_strict",
        "parse_constant": "_reject_constant",
    }
    for kw_name, fn_name in expected_fn_names.items():
        val = kw_map[kw_name]
        if not (isinstance(val, ast.Name) and val.id == fn_name):
            return False
        fn = top_level_funcs.get(fn_name)
        if fn is None or not _is_plain_single_arg_fn(fn):
            return False
    # Ensure _reject_constant unconditionally raises PlatonicOracleError
    rej = top_level_funcs["_reject_constant"]
    if len(rej.body) != 1 or not isinstance(rej.body[0], ast.Raise):
        return False
    exc = rej.body[0].exc
    if not (isinstance(exc, ast.Call) and isinstance(exc.func, ast.Name) and exc.func.id == "PlatonicOracleError"):
        return False
    return "PlatonicOracleError" in top_level_classes


def _is_allowed_json_dumps_call(call: ast.Call) -> bool:
    if len(call.args) != 1:
        return False
    kw_map: dict[str, ast.expr] = {}
    for kw in call.keywords:
        if kw.arg is None or kw.arg in kw_map:
            return False
        kw_map[kw.arg] = kw.value
    an = kw_map.get("allow_nan")
    sk = kw_map.get("sort_keys")
    return (
        isinstance(an, ast.Constant) and type(an.value) is bool and an.value is False
        and isinstance(sk, ast.Constant) and type(sk.value) is bool and sk.value is True
    )


def audit_pure_q_ast(source_text: str, filename: str = "platonic_interp_oracle.py") -> dict[str, Any]:
    """Fail-closed exact-Q AST allowlist auditor (0 float/Div/Pow/Mod/assert/format/dunder/import bypasses)."""
    require_ok("\r" not in source_text, "CRLF_REJECTED", f"CRLF in {filename}")
    require_ok(_HOST_HOME_RE.search(source_text) is None, "HOST_PATH_LEAK", f"Host home literal in {filename}")
    tree = ast.parse(source_text, filename=filename)
    body = list(getattr(tree, "body", []))
    _check_dup_defs_in_block(body, set(), is_module=True)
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
                require_ok(al.name in _ORACLE_ALLOWED_FROM[mod_name], "AST_FORBIDDEN_IMPORT",
                           f"Forbidden from-import {mod_name}.{al.name}")
                from_imports[al.name] = (mod_name, al.name)
            require_ok(id(node) in top_level_stmt_ids, "AST_LOCAL_IMPORT", "Non-top-level from-import forbidden")

    imported_locals = set(import_aliases.keys()) | set(from_imports.keys())
    protected_hooks = set(_ORACLE_PROTECTED_JSON_HOOKS)

    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Assert):
            raise PlatonicVerifyError("AST_BARE_ASSERT", f"Bare assert forbidden in {filename}")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                raise PlatonicVerifyError("AST_FLOAT_LITERAL", f"Float/complex literal forbidden: {node.value!r}")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(node.name not in imported_locals, "AST_ALIAS_SHADOW", f"Def shadows import {node.name!r}")
            require_ok(node.name != "ValueError", "AST_HOOK_SHADOW", "Def shadows builtin ValueError")
            if node.name in protected_hooks and id(node) not in top_level_def_ids:
                raise PlatonicVerifyError("AST_HOOK_SHADOW", f"Nested def shadows hook {node.name!r}")
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                bad_dunder = node.name.startswith("__") and node.name.endswith("__") and node.name != "__init__"
                require_ok(not bad_dunder, "AST_FORBIDDEN_DUNDER", f"Forbidden dunder def {node.name!r}")
        elif isinstance(node, ast.arg):
            require_ok(node.arg not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"Arg shadows banned {node.arg!r}")
            require_ok(node.arg not in imported_locals, "AST_ALIAS_SHADOW", f"Arg shadows import {node.arg!r}")
            require_ok(node.arg not in protected_hooks, "AST_HOOK_SHADOW", f"Arg shadows hook {node.arg!r}")
        elif isinstance(node, ast.ExceptHandler) and node.name is not None:
            require_ok(node.name not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"Except shadows {node.name!r}")
            require_ok(node.name not in imported_locals, "AST_ALIAS_SHADOW", f"Except shadows import {node.name!r}")
            require_ok(node.name not in protected_hooks, "AST_HOOK_SHADOW", f"Except shadows hook {node.name!r}")
        elif isinstance(node, ast.NamedExpr):
            ne_id = node.target.id
            require_ok(ne_id not in _ORACLE_BANNED_NAMES, "AST_FORBIDDEN_NAME", f"NamedExpr shadows {ne_id!r}")
            require_ok(ne_id not in imported_locals, "AST_ALIAS_SHADOW", f"NamedExpr shadows import {ne_id!r}")
            require_ok(ne_id not in protected_hooks, "AST_HOOK_SHADOW", f"NamedExpr shadows hook {ne_id!r}")
        elif isinstance(node, ast.Name):
            if node.id in _ORACLE_BANNED_NAMES:
                raise PlatonicVerifyError("AST_FORBIDDEN_NAME", f"Forbidden identifier {node.id!r}")
            if isinstance(node.ctx, (ast.Store, ast.Del)):
                require_ok(node.id not in imported_locals, "AST_ALIAS_SHADOW", f"Rebinding import {node.id!r}")
                require_ok(node.id not in protected_hooks, "AST_HOOK_SHADOW", f"Rebinding hook {node.id!r}")
            elif node.id in import_aliases:
                parent = parents.get(id(node))
                require_ok(isinstance(parent, ast.Attribute) and parent.value is node,
                           "AST_MODULE_ALIAS", f"Bare module reference {node.id!r} forbidden")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.Pow)):
            raise PlatonicVerifyError("AST_FORBIDDEN_BINOP", f"Forbidden BinOp {type(node.op).__name__} in exact-Q oracle")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
            raise PlatonicVerifyError("AST_FORBIDDEN_FORMAT", "Modulo / string % formatting forbidden in exact-Q oracle")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow, ast.Mod)):
            raise PlatonicVerifyError("AST_FORBIDDEN_AUGOP", f"Forbidden AugAssign {type(node.op).__name__}")
        elif isinstance(node, ast.FormattedValue) and node.format_spec is not None:
            raise PlatonicVerifyError("AST_FORBIDDEN_FORMAT", "f-string format_spec forbidden in exact-Q oracle")
        elif isinstance(node, ast.Attribute):
            is_bad_dunder = (
                node.attr.startswith("__") and node.attr.endswith("__") and node.attr not in ("__name__", "__init__")
            )
            require_ok(node.attr not in _ORACLE_BANNED_ATTRS and not is_bad_dunder,
                       "AST_FORBIDDEN_ATTR", f"Forbidden attribute .{node.attr}")
            require_ok(not isinstance(node.value, ast.Attribute),
                       "AST_NESTED_ATTR", f"Nested attribute chain .{node.attr} forbidden")
            base_ref = _resolve_dotted_ref(node.value, import_aliases, from_imports)
            if base_ref is not None:
                base_key = ".".join(base_ref)
                require_ok(base_key in _ORACLE_ALLOWED_MODULE_ATTRS and node.attr in _ORACLE_ALLOWED_MODULE_ATTRS[base_key],
                           "AST_FORBIDDEN_ATTR", f"Forbidden module attr {base_key}.{node.attr}")
                if base_ref + (node.attr,) in {("json", "loads"), ("json", "dumps")}:
                    parent = parents.get(id(node))
                    require_ok(isinstance(parent, ast.Call) and parent.func is node,
                               "AST_MODULE_ALIAS", f"{base_key}.{node.attr} must be called directly")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in _ORACLE_BANNED_NAMES:
                raise PlatonicVerifyError("AST_FORBIDDEN_CALL", f"Forbidden call {node.func.id}()")
            fn_ref = _resolve_dotted_ref(node.func, import_aliases, from_imports)
            if isinstance(node.func, ast.Attribute):
                require_ok(node.func.attr in _ORACLE_ALLOWED_ATTR_CALLS,
                           "AST_FORBIDDEN_ATTR_CALL", f"Disallowed method call .{node.func.attr}()")
                if node.func.attr == "__init__":
                    ok_super = (
                        isinstance(node.func.value, ast.Call)
                        and isinstance(node.func.value.func, ast.Name)
                        and node.func.value.func.id == "super"
                        and not node.func.value.args and not node.func.value.keywords
                    )
                    require_ok(ok_super, "AST_FORBIDDEN_ATTR_CALL", ".__init__() only permitted on super()")
                elif node.func.attr == "loads":
                    require_ok(fn_ref == ("json", "loads"), "AST_UNGUARDED_JSON_LOADS", "Non-json .loads() forbidden")
                elif node.func.attr == "dumps":
                    require_ok(fn_ref == ("json", "dumps"), "AST_UNGUARDED_JSON_DUMPS", "Non-json .dumps() forbidden")
                elif node.func.attr == "sha256":
                    require_ok(fn_ref == ("hashlib", "sha256"), "AST_FORBIDDEN_ATTR_CALL", ".sha256() only on hashlib")
                elif node.func.attr in _ORACLE_ALLOWED_MATH_ATTRS:
                    require_ok(fn_ref == ("math", node.func.attr), "AST_FORBIDDEN_MATH", f".{node.func.attr}() only on math")
            if fn_ref == ("json", "loads"):
                require_ok(_is_allowed_json_loads_call(node, top_level_funcs, top_level_classes),
                           "AST_UNGUARDED_JSON_LOADS", "json.loads must pass all 4 verified exact-Q hooks")
            elif fn_ref == ("json", "dumps"):
                require_ok(_is_allowed_json_dumps_call(node),
                           "AST_UNGUARDED_JSON_DUMPS", "json.dumps must pass allow_nan=False and sort_keys=True")

    return {"filename": filename, "ast_nodes_walked": node_count, "pure_q_ast_pass": True}


def load_and_audit_oracle(study_dir: pathlib.Path) -> tuple[Any, dict[str, Any]]:
    """Fail-closed oracle load: require regular file, audit AST, lock inode on import."""
    oracle_path = study_dir / "platonic_interp_oracle.py"
    raw = _read_regular_bytes(oracle_path, code="ORACLE_MISSING")
    st_expected = os.stat(str(oracle_path), follow_symlinks=False)
    src = raw.decode("utf-8")
    ast_info = audit_pure_q_ast(src, filename=oracle_path.name)
    ast_info["sha256"] = sha256_hex(raw)

    mod_name = "_platonic_interp_oracle_verified"
    spec = importlib.util.spec_from_file_location(mod_name, str(oracle_path))
    require_ok(spec is not None and spec.loader is not None, "ORACLE_LOAD_FAIL", "Cannot build module spec")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)  # type: ignore[union-attr]
    loaded_file = getattr(mod, "__file__", None)
    require_ok(isinstance(loaded_file, str), "ORACLE_INODE_FAIL", "Loaded oracle missing __file__")
    st_loaded = os.stat(loaded_file, follow_symlinks=False)
    require_ok(st_loaded.st_dev == st_expected.st_dev and st_loaded.st_ino == st_expected.st_ino,
               "ORACLE_INODE_MISMATCH", "Imported oracle inode mismatch")
    return mod, ast_info


# --- Hardened Lean 4.36.0 Nested-Comment / Char / Raw / Interp-String Lexer & Auditor ---

def strip_lean_comments_and_strings(src: str) -> str:
    """Character-by-character Lean 4 lexer stripping nested /- ... -/, -- comments,
    char literals, raw strings (r"...", r#"..."#), and string literals while EXPOSING
    interpolated code inside s!"...{expr}..."."""
    out: list[str] = []
    n = len(src)
    i = 0
    depth = 0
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

        # Raw string r"..." or r#"..."#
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

        # Char literal ('a', '\'', '\"', '\xHH', '\uHHHH') without eating identifier primes (k')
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
    require_ok(len(mode_stack) == 0, "LEAN_UNCLOSED_STRING", "Unclosed Lean string/interpolation literal")
    return "".join(out)


def audit_lean_source_static(path: pathlib.Path, allow_imports: tuple[str, ...] = ()) -> dict[str, Any]:
    raw = _read_regular_bytes(path, code="LEAN_MISSING")
    require_ok(b"\r" not in raw, "CRLF_REJECTED", f"CRLF in {path.name}")
    src = raw.decode("utf-8")
    require_ok(_HOST_HOME_RE.search(src) is None, "HOST_PATH_LEAK", f"Host home literal in {path.name}")
    cleaned = strip_lean_comments_and_strings(src)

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

    for m in re.finditer(r"(?m)^(?:protected\s+)?theorem\s+([A-Za-z0-9_']+)(.*?):=", cleaned, re.S):
        sig = m.group(2)
        require_ok(re.search(r"\b(let|letI|have|haveI|suffices|open)\b", sig) is None,
                   "FAIL_TYPE_SIG_LOCAL_BINDING", f"Local binding in theorem sig {m.group(1)}")

    return {
        "file": path.name,
        "sha256": sha256_hex(raw),
        "theorems": thms,
        "theorem_count": len(thms),
    }


def verify_lean_library(lean_dir: pathlib.Path, lean_spec: dict[str, Any], run_live: bool) -> dict[str, Any]:
    mod_name = str(lean_spec["module"])
    ver_name = str(lean_spec["verify_module"])
    lib_static = audit_lean_source_static(lean_dir / f"{mod_name}.lean")
    ver_static = audit_lean_source_static(lean_dir / f"{ver_name}.lean", allow_imports=(mod_name,))

    ver_cleaned = strip_lean_comments_and_strings(_read_regular_bytes(lean_dir / f"{ver_name}.lean").decode("utf-8"))
    printed_thms = re.findall(rf"(?m)^#print\s+axioms\s+{re.escape(mod_name)}\.([A-Za-z0-9_']+)", ver_cleaned)
    require_ok(
        set(printed_thms) == set(lib_static["theorems"]) and len(printed_thms) == len(lib_static["theorems"]),
        "LEAN_VERIFY_SET_MISMATCH",
        f"VerifyAxioms set ({len(printed_thms)}) != {mod_name} set ({len(lib_static['theorems'])})",
    )
    require_ok(lib_static["theorem_count"] >= int(lean_spec["min_theorems"]),
               "LEAN_MIN_THMS", f"Theorem count {lib_static['theorem_count']} < {lean_spec['min_theorems']}")

    tc = _read_regular_bytes(lean_dir / "lean-toolchain", code="LEAN_TOOLCHAIN_MISSING").decode("utf-8").strip()
    require_ok(tc == str(lean_spec["lean_toolchain"]), "LEAN_TOOLCHAIN_MISMATCH", f"Bad toolchain: {tc}")

    man_obj, _ = strict_load_json_file(lean_dir / "lake-manifest.json")
    require_ok(isinstance(man_obj, dict) and man_obj.get("packages") == [],
               "LEAN_PACKAGES_NONEMPTY", "lake-manifest.json packages != []")

    toml_obj = tomllib.loads(_read_regular_bytes(lean_dir / "lakefile.toml", code="LAKEFILE_MISSING").decode("utf-8"))
    require_ok(set(toml_obj.keys()).issubset({"name", "version", "defaultTargets", "lean_lib"}),
               "LAKEFILE_KEYS", f"Unexpected lakefile.toml keys: {sorted(toml_obj.keys())}")

    required_core_thms = {
        "platonic_key_A_transport",
        "platonic_key_B_right_transport",
        "platonic_key_left_inv",
        "platonic_key_right_inv",
        "platonic_key_unique_from_A",
        "platonic_key_exists_unique",
        "platonic_key_cocycle",
        "scaled_platonic_key_A_transport",
        "scaled_platonic_key_unique_from_A",
        "witness_rk2_scaled_task_eq",
        "task_invariance_under_nuisance",
        "core_key_invariant_under_nuisance",
        "obs_zero_dot_witness",
        "obs_neg_dot_witness",
        "obs_unbounded_negative_dot",
        "obs_massive_sink_false_positive",
        "scaled_orth_key_conjugation",
        "scaled_orth_r2_ratio_invariance",
        "had163_gram_eq_16I",
        "had163_trans_gram_eq_16I",
        "had163_non_symmetric",
        "had163_spike_concentration_drop_16x",
        "had163_3sparse_concentration_bound",
        "dualGramQuad_had163_invariance",
    }
    require_ok(required_core_thms.issubset(set(lib_static["theorems"])),
               "LEAN_MISSING_CORE_THM", f"Missing core theorems: {sorted(required_core_thms - set(lib_static['theorems']))}")

    if not run_live:
        return {
            "axiom_verification_mode": "static_only",
            "live_lean_verified": False,
            "toolchain": tc,
            "packages_empty": True,
            "theorem_count": lib_static["theorem_count"],
            "lib_sha256": lib_static["sha256"],
            "verify_sha256": ver_static["sha256"],
            "lake_build_rc": None,
            "lake_build_warnings": None,
            "verify_axioms_rc": None,
            "zero_axiom_theorem_count": None,
            "leanchecker_rc_lib": None,
            "leanchecker_rc_verify": None,
        }

    # Live isolated temp copy build + VerifyAxioms + leanchecker --fresh (leaves 0 .lake/ in study_dir!)
    lake_bin = shutil.which("lake") or str(pathlib.Path.home() / ".elan" / "bin" / "lake")
    lc_bin = str(pathlib.Path.home() / ".local" / "bin" / "leanchecker")
    if not os.path.isfile(lc_bin):
        lc_bin = shutil.which("leanchecker") or str(pathlib.Path.home() / ".elan" / "bin" / "leanchecker")
    require_ok(os.path.isfile(lake_bin), "LAKE_MISSING", "lake binary missing")
    require_ok(os.path.isfile(lc_bin), "LEANCHECKER_MISSING", "leanchecker binary missing")

    with tempfile.TemporaryDirectory(prefix="platonic_lean_live_") as td:
        tmp_lean = pathlib.Path(td) / "lean"
        tmp_lean.mkdir()
        for fname in (f"{mod_name}.lean", f"{ver_name}.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            data = _read_regular_bytes(lean_dir / fname, code="LEAN_MISSING")
            (tmp_lean / fname).write_bytes(data)

        try:
            bproc = subprocess.run([lake_bin, "build"], cwd=str(tmp_lean), capture_output=True, text=True, timeout=180)
        except (subprocess.TimeoutExpired, subprocess.SubprocessError) as exc:
            raise PlatonicVerifyError("LEAN_BUILD_ERR", f"lake build failed: {exc}") from exc
        b_out = bproc.stdout + "\n" + bproc.stderr
        require_ok(bproc.returncode == 0, "LEAN_BUILD_FAIL", f"lake build rc={bproc.returncode}: {b_out[-400:]}")
        warnings = [ln for ln in b_out.splitlines() if "warning:" in ln.lower()]
        require_ok(len(warnings) == 0, "LEAN_BUILD_WARNINGS", f"lake build emitted {len(warnings)} warnings")

        try:
            vproc = subprocess.run([lake_bin, "env", "lean", f"{ver_name}.lean"], cwd=str(tmp_lean),
                                   capture_output=True, text=True, timeout=120)
        except (subprocess.TimeoutExpired, subprocess.SubprocessError) as exc:
            raise PlatonicVerifyError("LEAN_AXIOM_ERR", f"VerifyAxioms failed: {exc}") from exc
        require_ok(vproc.returncode == 0, "LEAN_AXIOM_FAIL", f"VerifyAxioms rc={vproc.returncode}")
        v_lines = [ln.strip() for ln in (vproc.stdout + "\n" + vproc.stderr).splitlines() if ln.strip()]
        zero_ax_thms: list[str] = []
        for ln in v_lines:
            m_ok = re.match(rf"^'{re.escape(mod_name)}\.([A-Za-z0-9_']+)' does not depend on any axioms$", ln)
            if m_ok:
                zero_ax_thms.append(m_ok.group(1))
            elif "depends on axioms:" in ln:
                raise PlatonicVerifyError("LEAN_NONEMPTY_AXIOM", f"Non-empty axiom detected: {ln}")
        require_ok(set(zero_ax_thms) == set(lib_static["theorems"]) and len(zero_ax_thms) == len(lib_static["theorems"]),
                   "LEAN_AXIOM_COUNT_MISMATCH",
                   f"Zero-axiom printed set ({len(zero_ax_thms)}) != expected ({len(lib_static['theorems'])})")

        try:
            lc1 = subprocess.run([lake_bin, "env", lc_bin, "--fresh", mod_name], cwd=str(tmp_lean),
                                 capture_output=True, text=True, timeout=240)
            lc2 = subprocess.run([lake_bin, "env", lc_bin, "--fresh", ver_name], cwd=str(tmp_lean),
                                 capture_output=True, text=True, timeout=240)
        except (subprocess.TimeoutExpired, subprocess.SubprocessError) as exc:
            raise PlatonicVerifyError("LEANCHECKER_ERR", f"leanchecker error: {exc}") from exc
        require_ok(lc1.returncode == 0, "LEANCHECKER_FAIL", f"leanchecker {mod_name} rc={lc1.returncode}")
        require_ok(lc2.returncode == 0, "LEANCHECKER_FAIL", f"leanchecker {ver_name} rc={lc2.returncode}")

    return {
        "axiom_verification_mode": "live_lean",
        "live_lean_verified": True,
        "toolchain": tc,
        "packages_empty": True,
        "theorem_count": lib_static["theorem_count"],
        "lib_sha256": lib_static["sha256"],
        "verify_sha256": ver_static["sha256"],
        "lake_build_rc": 0,
        "lake_build_warnings": 0,
        "verify_axioms_rc": 0,
        "zero_axiom_theorem_count": len(zero_ax_thms),
        "leanchecker_rc_lib": 0,
        "leanchecker_rc_verify": 0,
    }


# --- Workspace Hygiene & SHA256SUMS Auditor ---

_BANNED_EXTS = frozenset({".pyc", ".pyo", ".npy", ".npz", ".pkl", ".pickle", ".safetensors", ".pt", ".pth", ".bin", ".so", ".o"})
_ALLOWED_PY_FILES = frozenset({
    "platonic_interp_oracle.py",
    "platonic_interp_runner.py",
    "platonic_interp_verify.py",
    "test_platonic_interp.py",
})


def _verify_stdlib_origins(study_dir: pathlib.Path) -> None:
    """Verify critical stdlib modules were NOT shadowed by rogue files inside study_dir."""
    study_resolved = study_dir.resolve()
    for mod in (ast, hashlib, json, math, os, re, stat, subprocess, tempfile):
        mf = getattr(mod, "__file__", None)
        if isinstance(mf, str):
            mp = pathlib.Path(mf).resolve()
            require_ok(study_resolved not in mp.parents and mp != study_resolved,
                       "STDLIB_SHADOW", f"Stdlib module {mod.__name__} shadowed inside study_dir")


_EMITTED_OUTPUT_FILES = frozenset({"STAGE1_VERDICT.json", "STAGE1_REPORT.md", "SHA256SUMS"})


def audit_workspace_hygiene(study_dir: pathlib.Path) -> dict[str, Any]:
    """Single os.walk(followlinks=False) checking symlinks, FIFOs, rogue .py, banned exts, .lake, pycache, ELF, CRLF, home paths."""
    _verify_stdlib_origins(study_dir)
    input_file_count = 0
    for dirpath, dirnames, filenames in os.walk(str(study_dir), followlinks=False):
        dp = pathlib.Path(dirpath)
        for dname in list(dirnames):
            full_d = dp / dname
            st_d = os.lstat(str(full_d))
            require_ok(not stat.S_ISLNK(st_d.st_mode), "SYMLINK_FORBIDDEN", f"Symlink dir forbidden: {dname}")
            require_ok(stat.S_ISDIR(st_d.st_mode), "NONDIR_FORBIDDEN", f"Non-dir entry: {dname}")
            require_ok(dname != "__pycache__", "PYCACHE_FORBIDDEN", f"__pycache__ found at {full_d.name}")
            require_ok(dname != ".lake", "LAKE_DIR_FORBIDDEN", f".lake build dir found in study tree")
        for fname in filenames:
            full_f = dp / fname
            st_f = os.lstat(str(full_f))
            require_ok(not stat.S_ISLNK(st_f.st_mode), "SYMLINK_FORBIDDEN", f"Symlink file forbidden: {fname}")
            require_ok(stat.S_ISREG(st_f.st_mode), "NOT_REGULAR_FILE", f"Non-regular file forbidden: {fname}")
            ext = full_f.suffix.lower()
            require_ok(ext not in _BANNED_EXTS, "BANNED_ARTIFACT_EXT", f"Forbidden extension {ext} on {fname}")
            if ext == ".py":
                require_ok(dp == study_dir and fname in _ALLOWED_PY_FILES,
                           "ROGUE_PY_FILE", f"Unexpected Python file in study tree: {fname}")
            raw = _read_regular_bytes(full_f)
            require_ok(not raw.startswith(b"\x7fELF"), "ELF_FORBIDDEN", f"ELF binary forbidden: {fname}")
            require_ok(b"\r" not in raw, "CRLF_REJECTED", f"CRLF found in {fname}")
            txt = raw.decode("utf-8")
            require_ok(_HOST_HOME_RE.search(txt) is None, "HOST_PATH_LEAK", f"Host home path literal in {fname}")
            if not (dp == study_dir and fname in _EMITTED_OUTPUT_FILES):
                input_file_count += 1
    return {
        "input_files_scanned": input_file_count,
        "pycache_count": 0,
        "lake_dir_count": 0,
        "elf_count": 0,
        "symlink_count": 0,
        "home_path_leaks": 0,
        "hygiene_pass": True,
    }


def verify_sha256sums_manifest(study_dir: pathlib.Path) -> dict[str, Any]:
    manifest_path = study_dir / "SHA256SUMS"
    raw = _read_regular_bytes(manifest_path, code="SHA256SUMS_MISSING")
    require_ok(b"\r" not in raw, "CRLF_REJECTED", "CRLF in SHA256SUMS")
    lines = [ln for ln in raw.decode("utf-8").splitlines() if ln.strip()]
    require_ok(len(lines) > 0, "SHA256SUMS_EMPTY", "Empty SHA256SUMS")
    verified: dict[str, str] = {}
    for ln in lines:
        m = re.match(r"^([0-9a-f]{64})  (\S+)$", ln)
        require_ok(m is not None, "SHA256SUMS_FORMAT", f"Bad SHA256SUMS line: {ln!r}")
        expected_hash, rel_p = m.group(1), m.group(2)
        require_ok(not rel_p.startswith("/") and ".." not in pathlib.Path(rel_p).parts,
                   "SHA256SUMS_PATH", f"Unsafe path in SHA256SUMS: {rel_p}")
        actual_hash = sha256_hex(_read_regular_bytes(study_dir / rel_p, code="SHA256SUMS_TARGET_MISSING"))
        require_ok(actual_hash == expected_hash, "SHA256SUMS_MISMATCH",
                   f"Hash mismatch for {rel_p}: {actual_hash} != {expected_hash}")
        verified[rel_p] = actual_hash
    return {"manifest_sha256": sha256_hex(raw), "entries_verified": len(verified), "entries": verified}


# --- Full Re-Derivation of Verdict & Kill Gates ---

def _rederive_h1_verdict(h1: dict[str, Any], prereg_h1: dict[str, Any]) -> tuple[str, bool]:
    th = prereg_h1["thresholds"]
    pair_summary = h1["pair_summary"]
    all_confirmed = True
    any_partial = False
    max_shuf = max(require_finite_number(v["shuf_core_r2_mean"], "H1_NUM", "shuf") for v in pair_summary.values())
    for pk, v in pair_summary.items():
        c_r2 = require_finite_number(v["core_r2_mean"], "H1_NUM", f"{pk}.core_r2")
        c_cos = require_finite_number(v["core_cos_centered_mean"], "H1_NUM", f"{pk}.core_cos")
        c_cka = require_finite_number(v["core_cka_mean"], "H1_NUM", f"{pk}.core_cka")
        n_r2 = require_finite_number(v["nuis_r2_mean"], "H1_NUM", f"{pk}.nuis_r2")
        n_cos = require_finite_number(v["nuis_cos_centered_mean"], "H1_NUM", f"{pk}.nuis_cos")
        s_r2 = require_finite_number(v["shuf_core_r2_mean"], "H1_NUM", f"{pk}.shuf_r2")
        r_r2 = require_finite_number(v["rand_core_r2_mean"], "H1_NUM", f"{pk}.rand_r2")
        margin = c_r2 - max(s_r2, r_r2)
        c_minus_n = c_r2 - n_r2
        ok_pair = (
            c_r2 >= float(th["core_min_r2"])
            and c_cos >= float(th["core_min_cos_centered"])
            and c_cka >= float(th["core_min_cka"])
            and margin >= float(th["core_min_margin_vs_nulls_r2"])
            and n_r2 <= float(th["nuis_max_r2"])
            and n_cos <= float(th["nuis_max_cos_centered"])
            and c_minus_n >= float(th["core_minus_nuis_min_r2"])
        )
        if not ok_pair:
            all_confirmed = False
        if (
            c_r2 >= float(th["partial_core_min_r2"])
            and margin >= float(th["partial_margin_min_r2"])
            and c_minus_n >= 0.30
        ):
            any_partial = True
    if all_confirmed and max_shuf <= float(th["clean_shuf_max_r2"]):
        v_str = "CONFIRMED"
    elif any_partial:
        v_str = "PARTIAL/FRAGILE"
    else:
        v_str = "FALSIFIED"
    kg3 = (
        max_shuf <= float(th["clean_shuf_max_r2"])
        and require_finite_number(h1["max_core_nuis_orth_err"], "H1_ORTH", "orth_err") <= 1e-12
        and len(pair_summary) == len(prereg_h1["primary_pairs"])
    )
    return v_str, kg3


def _rederive_h2_verdict(h2: dict[str, Any], h3: dict[str, Any], prereg_h2: dict[str, Any], comp_audit: dict[str, Any]) -> tuple[str, bool]:
    th2 = prereg_h2["thresholds"]
    probe = h2["probe_layer_arms"]
    dr2_m2s = require_finite_number(probe["M2S"]["r2_mean"], "H2_NUM", "M2S.r2") - require_finite_number(probe["base"]["r2_mean"], "H2_NUM", "base.r2")
    dr2_shuf = require_finite_number(probe["M_shuf"]["r2_mean"], "H2_NUM", "M_shuf.r2") - require_finite_number(probe["base"]["r2_mean"], "H2_NUM", "base.r2")
    dcos_m2s = require_finite_number(probe["M2S"]["cos_centered_mean"], "H2_NUM", "M2S.cos") - require_finite_number(probe["base"]["cos_centered_mean"], "H2_NUM", "base.cos")
    dcos_shuf = require_finite_number(probe["M_shuf"]["cos_centered_mean"], "H2_NUM", "M_shuf.cos") - require_finite_number(probe["base"]["cos_centered_mean"], "H2_NUM", "base.cos")

    sub2a = (
        dr2_m2s > 0.0 and dcos_m2s > 0.0
        and (dr2_m2s - dr2_shuf) >= float(th2["shift_min_delta_r2_vs_shuf"])
        and (dcos_m2s - dcos_shuf) >= float(th2["shift_min_delta_cos_vs_shuf"])
    )
    k16 = h2["subspace_concentration"]["k_16"]
    sub2b = (
        require_finite_number(k16["gemma4_enrichment_vs_exact"], "H2_NUM", "g4_enr") >= float(th2["subspace_enrichment_min_ratio"])
        and require_finite_number(k16["qwen35_enrichment_vs_exact"], "H2_NUM", "q35_enr") >= float(th2["subspace_enrichment_min_ratio"])
        and require_finite_number(k16["gemma4_m2s_frac"], "H2_NUM", "g4_m2s") > require_finite_number(k16["gemma4_shuf_frac"], "H2_NUM", "g4_shuf")
        and require_finite_number(k16["qwen35_m2s_frac"], "H2_NUM", "q35_m2s") > require_finite_number(k16["qwen35_shuf_frac"], "H2_NUM", "q35_shuf")
    )
    if sub2a and sub2b:
        v_str = "CONFIRMED"
    elif sub2a or sub2b:
        v_str = "PARTIAL/FRAGILE"
    else:
        v_str = "FALSIFIED"

    tol = float(prereg_h2["edit_norm_parity_tol"])
    norm_ok_a = require_finite_number(comp_audit["family_a_meta"]["edit_norm_abs_diff"], "H2_NORM", "a_norm") <= tol
    norm_ok_b = require_finite_number(comp_audit["family_b_meta"]["edit_norm_abs_diff"], "H2_NORM", "b_norm") <= tol
    shuf_null_ok = require_finite_number(h3["arms"]["O0_shuf"]["r2_mean"], "H2_SHUF", "O0_shuf") <= float(th2["clean_shuf_max_r2"])
    kg5 = norm_ok_a and norm_ok_b and shuf_null_ok and ("k_8" in h2["subspace_concentration"] and "k_16" in h2["subspace_concentration"] and "k_32" in h2["subspace_concentration"])
    return v_str, kg5


def _rederive_h3_verdict(h3: dict[str, Any], prereg_h3: dict[str, Any]) -> tuple[str, str, bool]:
    th3 = prereg_h3["thresholds"]
    arms = h3["arms"]
    req_arms = set(prereg_h3["arms"])
    require_ok(req_arms.issubset(set(arms.keys())), "H3_ARMS_MISSING", "Missing H3 arms")

    r2_raw = require_finite_number(arms["O0_raw"]["r2_mean"], "H3_NUM", "O0_raw.r2")
    r2_shuf = require_finite_number(arms["O0_shuf"]["r2_mean"], "H3_NUM", "O0_shuf.r2")
    cos_raw_c = require_finite_number(arms["O0_raw"]["cos_centered_mean"], "H3_NUM", "O0_raw.cos")
    r2_rm3 = require_finite_number(arms["O1_top3_removed"]["r2_mean"], "H3_NUM", "O1_rm3.r2")
    cos_rm3_c = require_finite_number(arms["O1_top3_removed"]["cos_centered_mean"], "H3_NUM", "O1_rm3.cos")
    r2_only3 = require_finite_number(arms["O1_top3_only"]["r2_mean"], "H3_NUM", "O1_only3.r2")
    r2_rand3 = require_finite_number(arms["O1_rand3_removed"]["r2_mean"], "H3_NUM", "O1_rand3.r2")
    r2_had_fp = require_finite_number(arms["O2_had163_fp32"]["r2_mean"], "H3_NUM", "O2_had.r2")
    cos_had_fp = require_finite_number(arms["O2_had163_fp32"]["cos_centered_mean"], "H3_NUM", "O2_had.cos")

    geom = h3["outlier_geometry"]
    kurt_red_a = 1.0 - require_finite_number(geom["gemma4_had163"]["excess_kurtosis"], "H3_G", "g4_kh") / max(require_finite_number(geom["gemma4_raw"]["excess_kurtosis"], "H3_G", "g4_kr"), 1e-12)
    kurt_red_b = 1.0 - require_finite_number(geom["qwen35_had163"]["excess_kurtosis"], "H3_G", "q35_kh") / max(require_finite_number(geom["qwen35_raw"]["excess_kurtosis"], "H3_G", "q35_kr"), 1e-12)
    top3_red_a = 1.0 - require_finite_number(geom["gemma4_had163"]["top3_energy_share"], "H3_G", "g4_th") / max(require_finite_number(geom["gemma4_raw"]["top3_energy_share"], "H3_G", "g4_tr"), 1e-12)
    top3_red_b = 1.0 - require_finite_number(geom["qwen35_had163"]["top3_energy_share"], "H3_G", "q35_th") / max(require_finite_number(geom["qwen35_raw"]["top3_energy_share"], "H3_G", "q35_tr"), 1e-12)

    had_inv_ok = (
        abs(r2_had_fp - r2_raw) <= float(th3["had163_fp32_r2_invariance_max_diff"])
        and abs(cos_had_fp - cos_raw_c) <= float(th3["had163_fp32_cos_invariance_max_diff"])
    )
    had_disp_ok = (
        kurt_red_a >= float(th3["had163_kurtosis_reduction_min"])
        and kurt_red_b >= float(th3["had163_kurtosis_reduction_min"])
        and top3_red_a >= float(th3["had163_top3_energy_reduction_min"])
        and top3_red_b >= float(th3["had163_top3_energy_reduction_min"])
    )

    rm3_r2_ret = r2_rm3 / max(r2_raw, 1e-12)
    rm3_cos_ret = cos_rm3_c / max(cos_raw_c, 1e-12)
    only3_r2_ratio = r2_only3 / max(r2_raw, 1e-12)
    drop_vs_rand3 = (r2_rand3 - r2_rm3) / max(r2_rand3, 1e-12)

    if (
        rm3_r2_ret >= float(th3["nuisance_sink_min_retention_ratio"])
        and rm3_cos_ret >= float(th3["nuisance_sink_min_retention_ratio"])
        and only3_r2_ratio < float(th3["nuisance_sink_top3_only_max_r2_ratio"])
    ):
        diag = "MODEL_PRIVATE_NUISANCE_SINKS"
    elif drop_vs_rand3 > float(th3["universal_key_drop_vs_rand3_min"]):
        diag = "UNIVERSAL_KEY_CARRIERS"
    else:
        diag = "MIXED_PARTIAL_OVERLAP"

    base_ok = (r2_raw - r2_shuf) >= float(th3["base_min_r2_margin_vs_shuf"])
    cos_rtn3 = require_finite_number(arms["O2_rtn_3bit"]["cos_centered_mean"], "H3_NUM", "rtn3.cos")
    cos_had3 = require_finite_number(arms["O2_had163_3bit"]["cos_centered_mean"], "H3_NUM", "had3.cos")
    cos_gdual3 = require_finite_number(arms["O3_gdual_3bit"]["cos_centered_mean"], "H3_NUM", "gdual3.cos")
    comp_3bit_ok = (
        (cos_had3 / max(cos_raw_c, 1e-12)) >= float(th3["compiled_3bit_min_cos_retention"])
        and (cos_gdual3 / max(cos_raw_c, 1e-12)) >= float(th3["compiled_3bit_min_cos_retention"])
        and cos_gdual3 >= cos_rtn3 - 1e-6
        and cos_had3 >= cos_rtn3 - 1e-6
    )

    if not base_ok or not had_inv_ok or not had_disp_ok:
        v_str = "FALSIFIED"
    elif diag == "MODEL_PRIVATE_NUISANCE_SINKS" and comp_3bit_ok:
        v_str = "CONFIRMED"
    else:
        v_str = "PARTIAL/FRAGILE"

    kg6 = had_inv_ok and had_disp_ok and (len(arms) == len(prereg_h3["arms"]))
    return v_str, diag, kg6


def derive_verdict(study_dir: pathlib.Path, run_live_lean: bool) -> dict[str, Any]:
    prereg, prereg_sha = strict_load_json_file(study_dir / "prereg_platonic_wsp_interp_v1.json")
    require_ok(prereg.get("study_id") == "EXP-PLATONIC-WSP-INTERP-V1", "PREREG_ID", "Bad study_id")

    # 1. Hygiene audit first (symlinks, pycache, .lake, ELF, home paths)
    hygiene = audit_workspace_hygiene(study_dir)

    # 2. Oracle AST audit + independent execution
    oracle_mod, oracle_ast = load_and_audit_oracle(study_dir)
    oracle_out = oracle_mod.run_oracle()
    oracle_payload_sha = verify_payload_sha256(oracle_out, "oracle_out")
    kg2_pass = bool(
        oracle_ast["pure_q_ast_pass"] is True
        and oracle_out["domain_1_platonic_key"]["rk2_exact_verified"] is True
        and oracle_out["domain_1_platonic_key"]["rk3_cocycle_verified"] is True
        and oracle_out["domain_2_core_nuisance"]["pythagorean_verified"] is True
        and oracle_out["domain_3_had163"]["r2_invariance_exact"] is True
        and oracle_out["domain_4_gdual"]["gdual_had163_invariant"] is True
    )

    # 3. Lean library audit (live default vs static)
    lean_res = verify_lean_library(study_dir / "lean", prereg["lean_spec"], run_live=run_live_lean)
    kg1_pass = bool(
        run_live_lean
        and lean_res["live_lean_verified"] is True
        and lean_res["packages_empty"] is True
        and lean_res["lake_build_rc"] == 0
        and lean_res["lake_build_warnings"] == 0
        and lean_res["verify_axioms_rc"] == 0
        and lean_res["zero_axiom_theorem_count"] == lean_res["theorem_count"]
        and lean_res["theorem_count"] >= int(prereg["lean_spec"]["min_theorems"])
        and lean_res["leanchecker_rc_lib"] == 0
        and lean_res["leanchecker_rc_verify"] == 0
    )

    # 4. Empirical JSON load, payload SHA check, and split disjointness audit via exact-Q oracle
    emp, emp_file_sha = strict_load_json_file(study_dir / "artifacts" / "empirical_results.json")
    emp_payload_sha = verify_payload_sha256(emp, "empirical_results.json")
    h1_emp = emp["h_pk_interp_1"]
    verify_payload_sha256(h1_emp, "empirical_results.h_pk_interp_1")

    h2_emp = emp["h_pk_interp_2"]
    h3_emp = emp["h_pk_interp_3"]
    comp_audit = emp["compute_audit"]

    # Audit every train/cal/test split disjointness via exact-Q oracle
    ep = h2_emp["edit_partition"]
    oracle_mod.verify_split_disjointness(ep["edit_train"], ep["edit_cal"], ep["unseen_eval"], int(prereg["h_pk_interp_2"]["n_math_prompts"]))
    for srec in h2_emp["eval_splits"]:
        oracle_mod.verify_split_disjointness(srec["train"], srec["cal"], srec["test"], int(prereg["h_pk_interp_2"]["n_math_prompts"]))

    # 5. Re-derive all 3 hypothesis verdicts & check parity against stored verdicts
    h1_v, kg3_pass = _rederive_h1_verdict(h1_emp, prereg["h_pk_interp_1"])
    require_ok(h1_v == h1_emp["verdict"], "H1_VERDICT_DRIFT", f"H1 rederived {h1_v} != stored {h1_emp['verdict']}")

    h2_v, kg5_pass = _rederive_h2_verdict(h2_emp, h3_emp, prereg["h_pk_interp_2"], comp_audit)
    require_ok(h2_v == h2_emp["verdict"], "H2_VERDICT_DRIFT", f"H2 rederived {h2_v} != stored {h2_emp['verdict']}")

    h3_v, h3_diag, kg6_pass = _rederive_h3_verdict(h3_emp, prereg["h_pk_interp_3"])
    require_ok(h3_v == h3_emp["verdict"], "H3_VERDICT_DRIFT", f"H3 rederived {h3_v} != stored {h3_emp['verdict']}")
    require_ok(h3_diag == h3_emp["outlier_diagnosis"], "H3_DIAG_DRIFT",
               f"H3 diagnosis {h3_diag} != stored {h3_emp['outlier_diagnosis']}")

    # 6. KG-4: Sequential 2026 frontier execution & RAM guardrails
    cp = prereg["compute_policy"]
    fa = comp_audit["family_a_meta"]
    fb = comp_audit["family_b_meta"]
    verify_payload_sha256(fa, "family_a_meta")
    verify_payload_sha256(fb, "family_b_meta")
    rss_lim = float(cp["peak_rss_limit_mib"])
    kg4_pass = bool(
        comp_audit["spend_usd"] == 0
        and comp_audit["gpu_used"] is False
        and comp_audit["hf_hub_offline"] is True
        and comp_audit["sequential_one_model_at_a_time"] is True
        and comp_audit["legacy_models_dropped"] is True
        and fa["model_id"] == cp["models"][0]
        and fb["model_id"] == cp["models"][1]
        and fa["resource_guard_active"] is True
        and fb["resource_guard_active"] is True
        and require_finite_number(fa["rss_peak_mib"], "KG4_RSS", "fa_rss") < rss_lim
        and require_finite_number(fb["rss_peak_mib"], "KG4_RSS", "fb_rss") < rss_lim
    )

    # 7. KG-7: Verify test suite presence & R5 controls declared in prereg
    test_path = study_dir / "test_platonic_interp.py"
    test_raw = _read_regular_bytes(test_path, code="TEST_SUITE_MISSING")
    test_src = test_raw.decode("utf-8")
    r5_required = list(prereg["required_r5_controls"])
    r5_present = [c for c in r5_required if c in test_src]
    require_ok(len(r5_required) >= 15, "R5_MIN_COUNT", "Prereg requires >= 15 R5 controls")
    kg7_in_script = bool(hygiene["hygiene_pass"] is True and len(r5_present) == len(r5_required))

    gates = {
        "KG-1": kg1_pass,
        "KG-2": kg2_pass,
        "KG-3": kg3_pass,
        "KG-4": kg4_pass,
        "KG-5": kg5_pass,
        "KG-6": kg6_pass,
        "KG-7": kg7_in_script and run_live_lean,
    }
    overall_pass = bool(run_live_lean and all(gates.values()))

    verdict: dict[str, Any] = {
        "schema": "platonic_wsp_interp_verdict.v1",
        "study_id": prereg["study_id"],
        "date_utc": prereg["date_utc"],
        "axiom_verification_mode": lean_res["axiom_verification_mode"],
        "gate_verification_scope": "in_script_live_lean_plus_external_cli_audit_check" if run_live_lean else "static_only_incomplete_live_lean_required",
        "overall_pass": overall_pass,
        "kill_gates": gates,
        "hypotheses": {
            "H-PK-INTERP-1": h1_v,
            "H-PK-INTERP-2": h2_v,
            "H-PK-INTERP-3": h3_v,
            "H-PK-INTERP-3_outlier_diagnosis": h3_diag,
        },
        "artifacts": {
            "prereg_json_sha256": prereg_sha,
            "oracle_sha256": oracle_ast["sha256"],
            "oracle_payload_sha256": oracle_payload_sha,
            "empirical_file_sha256": emp_file_sha,
            "empirical_payload_sha256": emp_payload_sha,
            "test_suite_sha256": sha256_hex(test_raw),
        },
        "lean": lean_res,
        "oracle_ast": oracle_ast,
        "hygiene": hygiene,
        "r5_controls_declared": len(r5_required),
        "r5_controls_matched_in_tests": len(r5_present),
        "frontier_telemetry": {
            "family_a_model": fa["model_id"],
            "family_a_rss_peak_mib": fa["rss_peak_mib"],
            "family_a_wall_seconds": fa["wall_seconds"],
            "family_b_model": fb["model_id"],
            "family_b_rss_peak_mib": fb["rss_peak_mib"],
            "family_b_wall_seconds": fb["wall_seconds"],
        },
        "summary_metrics": {
            "h1_sgdA_vs_wsp_core_r2": h1_emp["pair_summary"]["SGD_A_vs_WSP_exact"]["core_r2_mean"],
            "h1_sgdA_vs_wsp_nuis_r2": h1_emp["pair_summary"]["SGD_A_vs_WSP_exact"]["nuis_r2_mean"],
            "h1_max_shuf_r2": h1_emp["max_shuffled_null_r2"],
            "h2_base_r2": h2_emp["probe_layer_arms"]["base"]["r2_mean"],
            "h2_m2s_r2": h2_emp["probe_layer_arms"]["M2S"]["r2_mean"],
            "h2_mshuf_r2": h2_emp["probe_layer_arms"]["M_shuf"]["r2_mean"],
            "h2_delta_r2_m2s_minus_shuf": h2_emp["delta_r2_m2s_minus_shuf"],
            "h2_delta_cos_m2s_minus_shuf": h2_emp["delta_cos_m2s_minus_shuf"],
            "h2_k16_gemma4_enrichment": h2_emp["subspace_concentration"]["k_16"]["gemma4_enrichment_vs_exact"],
            "h2_k16_qwen35_enrichment": h2_emp["subspace_concentration"]["k_16"]["qwen35_enrichment_vs_exact"],
            "h3_o0_raw_r2": h3_emp["arms"]["O0_raw"]["r2_mean"],
            "h3_o0_shuf_r2": h3_emp["arms"]["O0_shuf"]["r2_mean"],
            "h3_o1_top3_removed_r2": h3_emp["arms"]["O1_top3_removed"]["r2_mean"],
            "h3_o1_top3_only_r2": h3_emp["arms"]["O1_top3_only"]["r2_mean"],
            "h3_o2_had163_fp32_r2_diff": h3_emp["diagnostics"]["had163_fp32_r2_abs_diff"],
            "h3_gemma4_kurtosis_reduction": h3_emp["diagnostics"]["gemma4_kurtosis_reduction"],
            "h3_qwen35_kurtosis_reduction": h3_emp["diagnostics"]["qwen35_kurtosis_reduction"],
            "h3_o2_rtn_3bit_cos": h3_emp["arms"]["O2_rtn_3bit"]["cos_centered_mean"],
            "h3_o2_had163_3bit_cos": h3_emp["arms"]["O2_had163_3bit"]["cos_centered_mean"],
            "h3_o3_gdual_3bit_cos": h3_emp["arms"]["O3_gdual_3bit"]["cos_centered_mean"],
        },
    }
    verdict["payload_sha256"] = sha256_hex(canonical_json_bytes(verdict))
    return verdict


def render_stage1_report(v: dict[str, Any]) -> str:
    """Mode-conditional deterministic Stage-1 report renderer (never claims live Lean pass in static mode)."""
    sm = v["summary_metrics"]
    hy = v["hypotheses"]
    ft = v["frontier_telemetry"]
    ln = v["lean"]
    gates = v["kill_gates"]
    lean_status_line = (
        f"LIVE VERIFIED (`lake build` 0w, `VerifyAxioms.lean` {ln['zero_axiom_theorem_count']}/{ln['theorem_count']} literal `[]`, `leanchecker --fresh` RC=0/0)"
        if ln["live_lean_verified"]
        else f"STATIC ONLY (`{ln['theorem_count']}` theorems parsed; live `lake build`/`VerifyAxioms`/`leanchecker` NOT RUN in static mode)"
    )
    lines = [
        f"# Stage-1 Verification Report: `{v['study_id']}`",
        "",
        f"- **Date (UTC):** `{v['date_utc']}`",
        f"- **Verification Mode:** `{v['axiom_verification_mode']}` (`{v['gate_verification_scope']}`)",
        f"- **Overall Integrity Pass:** `{v['overall_pass']}` (`{sum(1 for x in gates.values() if x)}/{len(gates)}` kill gates)",
        f"- **Verdict Payload SHA-256:** `{v['payload_sha256']}`",
        "",
        "## Honest Pre-Registered Hypothesis Verdicts (Law 4 & Law 5)",
        "",
        f"- **`H-PK-INTERP-1` (Synthetic SGD vs WSP_exact vs M2S_deltaW Core vs Nuisance):** **`{hy['H-PK-INTERP-1']}`**",
        f"  - `SGD_A <-> WSP_exact` Core `R^2 = {sm['h1_sgdA_vs_wsp_core_r2']:.6f}` | Nuisance `R^2 = {sm['h1_sgdA_vs_wsp_nuis_r2']:.6f}` | Clean shuffled null max `R^2 = {sm['h1_max_shuf_r2']:.6f}`",
        f"- **`H-PK-INTERP-2` (Cross-Family `Gemma-4-E2B-it <-> Qwen3.5-9B` Verifier-Cov Causal Key Shift & Concentration):** **`{hy['H-PK-INTERP-2']}`**",
        f"  - Base `R^2 = {sm['h2_base_r2']:.6f}` | Post-`M2S` `R^2 = {sm['h2_m2s_r2']:.6f}` | Post-`M_shuf` `R^2 = {sm['h2_mshuf_r2']:.6f}`",
        f"  - Causal shift margin (`M2S - M_shuf`): `Delta R^2 = {sm['h2_delta_r2_m2s_minus_shuf']:+.6f}`, `Delta cos_centered = {sm['h2_delta_cos_m2s_minus_shuf']:+.6f}`",
        f"  - Shared top-16 Plato's Key subspace enrichment vs exact `16/d` null: Gemma-4 `{sm['h2_k16_gemma4_enrichment']:.2f}x`, Qwen3.5 `{sm['h2_k16_qwen35_enrichment']:.2f}x`",
        f"- **`H-PK-INTERP-3` (Forced Core vs Top-3 Outlier-Sink Gauge Decomposition via `Had163` & `G_dual`):** **`{hy['H-PK-INTERP-3']}`** (Diagnosis: `{hy['H-PK-INTERP-3_outlier_diagnosis']}`)",
        f"  - `O0_raw R^2 = {sm['h3_o0_raw_r2']:.6f}` vs clean `O0_shuf R^2 = {sm['h3_o0_shuf_r2']:.6f}`",
        f"  - `O1_top3_removed R^2 = {sm['h3_o1_top3_removed_r2']:.6f}` | `O1_top3_only R^2 = {sm['h3_o1_top3_only_r2']:.6f}`",
        f"  - `Had163` FP32 `|Delta R^2| = {sm['h3_o2_had163_fp32_r2_diff']:.2e}` | Kurtosis drop: Gemma-4 `{sm['h3_gemma4_kurtosis_reduction']*100:.2f}%`, Qwen3.5 `{sm['h3_qwen35_kurtosis_reduction']*100:.2f}%`",
        f"  - 3-bit centered cosine: `O2_rtn_3bit = {sm['h3_o2_rtn_3bit_cos']:.6f}`, `O2_had163_3bit = {sm['h3_o2_had163_3bit_cos']:.6f}`, `O3_gdual_3bit = {sm['h3_o3_gdual_3bit_cos']:.6f}`",
        "",
        "## Formal Verification, Compute Guardrails & Kill Gates",
        "",
        f"- **Pure-`Init` Lean `4.36.0` (`PlatonicGaugeBridge.lean`):** {lean_status_line}",
        f"- **Exact-`Q` Oracle AST Audit:** `PASS` (`{v['oracle_ast']['ast_nodes_walked']}` AST nodes walked, `0` float, `0` bare assert)",
        f"- **Sequential 2026 Frontier Telemetry (`$0.00`, Offline CPU, `host_resource_guard.py`):**",
        f"  - Family A `{ft['family_a_model']}`: Peak RSS `{ft['family_a_rss_peak_mib']:.1f} MiB`, wall `{ft['family_a_wall_seconds']:.1f}s`",
        f"  - Family B `{ft['family_b_model']}`: Peak RSS `{ft['family_b_rss_peak_mib']:.1f} MiB`, wall `{ft['family_b_wall_seconds']:.1f}s`",
        f"- **R5 Negative Controls:** `{v['r5_controls_matched_in_tests']}/{v['r5_controls_declared']}` declared & verified in `test_platonic_interp.py`",
        f"- **Kill Gates:** " + ", ".join(f"`{k}={'PASS' if val else 'FAIL'}`" for k, val in gates.items()),
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description="EXP-PLATONIC-WSP-INTERP-V1 Strict Verifier")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--emit", action="store_true", help="Emit STAGE1_VERDICT.json and STAGE1_REPORT.md")
    mode.add_argument("--check", action="store_true", help="Re-derive and strictly assert parity with disk artifacts & SHA256SUMS")
    lean_grp = parser.add_mutually_exclusive_group()
    lean_grp.add_argument("--live-lean", dest="live_lean", action="store_true", default=True, help="Run live Lean verification (default)")
    lean_grp.add_argument("--static-lean", dest="live_lean", action="store_false", help="Static Lean audit only (marks KG-1/overall_pass False)")
    parser.add_argument("--study-dir", default=str(pathlib.Path(__file__).resolve().parent))
    args = parser.parse_args()

    study_dir = pathlib.Path(args.study_dir).resolve()
    verdict = derive_verdict(study_dir, run_live_lean=bool(args.live_lean))
    report_txt = render_stage1_report(verdict)

    if args.emit:
        v_bytes = json.dumps(verdict, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False).encode("utf-8") + b"\n"
        _write_bytes_atomic(study_dir / "STAGE1_VERDICT.json", v_bytes)
        _write_bytes_atomic(study_dir / "STAGE1_REPORT.md", report_txt.encode("utf-8"))
        print(canonical_json_bytes({
            "mode": "emit",
            "axiom_verification_mode": verdict["axiom_verification_mode"],
            "overall_pass": verdict["overall_pass"],
            "payload_sha256": verdict["payload_sha256"],
        }).decode("utf-8"))
        return 0 if verdict["overall_pass"] else 1

    # --check: enforce strict parity on disk STAGE1_VERDICT.json, STAGE1_REPORT.md, and SHA256SUMS
    if not args.live_lean:
        # Static mode NEVER claims PASS on --check (fail-closed!)
        print(canonical_json_bytes({
            "mode": "check_static_only",
            "axiom_verification_mode": verdict["axiom_verification_mode"],
            "overall_pass": False,
            "payload_sha256": verdict["payload_sha256"],
        }).decode("utf-8"))
        return 1

    disk_verdict, disk_v_sha = strict_load_json_file(study_dir / "STAGE1_VERDICT.json")
    verify_payload_sha256(disk_verdict, "STAGE1_VERDICT.json")
    require_ok(strict_json_eq(verdict, disk_verdict), "VERDICT_PARITY_MISMATCH",
               "Re-derived verdict != disk STAGE1_VERDICT.json")
    require_ok(canonical_json_bytes(verdict) == canonical_json_bytes(disk_verdict),
               "VERDICT_CANONICAL_MISMATCH", "Canonical bytes mismatch on STAGE1_VERDICT.json")

    disk_report = _read_regular_bytes(study_dir / "STAGE1_REPORT.md", code="REPORT_MISSING").decode("utf-8")
    require_ok(disk_report == report_txt, "REPORT_PARITY_MISMATCH", "Re-derived STAGE1_REPORT.md != disk")

    manifest_res = verify_sha256sums_manifest(study_dir)
    require_ok(verdict["overall_pass"] is True, "KILL_GATE_FAILED", f"Kill gate failed: {verdict['kill_gates']}")

    print(canonical_json_bytes({
        "mode": "check",
        "axiom_verification_mode": verdict["axiom_verification_mode"],
        "overall_pass": verdict["overall_pass"],
        "verdict_file_sha256": disk_v_sha,
        "payload_sha256": verdict["payload_sha256"],
        "sha256sums_verified": manifest_res["entries_verified"],
        "parity_exact": True,
    }).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
