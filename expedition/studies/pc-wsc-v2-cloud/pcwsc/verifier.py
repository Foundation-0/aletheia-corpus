#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed bundle, exact-Q AST, JSON, Lake project, and Lean 4.36.0 verifier for pcwsc.

Implements strict verification:
  - Segment-by-segment O_DIRECTORY|O_NOFOLLOW ancestor walk + O_RDONLY|O_NOFOLLOW|O_NONBLOCK
    + fstat(S_ISREG) regular-file reading (rejects symlinked ancestors and leaves)
  - LF-only UTF-8 and finite JSON parsing (duplicate-key rejection, NaN/Inf rejection,
    float overflow/underflow and -0.0 rejection via math.copysign, strict exact-Q parsing)
  - Full ast.walk(tree) pure-Q AST audit on pcwsc/oracle.py and pcwsc/cert_emitter.py
    (bans import aliases, module rebinding, Path.read_text/write_text, ast.Mod, f-string
    format_spec, float/div/pow/assert escapes)
  - Character-by-character nested-comment, raw-string, interpolated-string (interp_stack),
    and char-literal Lean 4.36.0 lexer and static axiom/tactic/directive audit
  - Closed-keyset and zero-X_eval-peeking enforcement on apriori_cal_cert
  - Full weights_pack <-> certificate cross-checks (model_id, mode, bits, seed, layer sums,
    independent expected_bit_budget recomputation, calibration_tokens_sha256, embedded
    tensor payload SHA-256 verification, and rolling all_tensors_sha256)
  - Standalone Lake project validation (whitelisted lakefile.toml via tomllib, zero-package
    lake-manifest.json, lean-toolchain, VerifyCertAxioms.lean)
  - Live isolated `lake build` (0w) + `#print axioms` (100% []) + `leanchecker --fresh` (RC=0)
"""

from __future__ import annotations

import ast
import base64
import json
import math
import os
from pathlib import Path
import re
import stat
import tomllib
from typing import Any
import unicodedata

from pcwsc.cert_emitter import (
    EXPECTED_CERT_THEOREM_COUNT,
    LEAN_NAMESPACE,
    LEAN_TOOLCHAIN,
    VERIFY_AXIOMS_MODULE,
    render_lean_cert_source,
    render_standalone_lake_files,
    verify_lean_cert_live,
)
from pcwsc.oracle import (
    SCALE_DENOM,
    canonical_json_bytes,
    exact_effective_bpw,
    exact_layer_bits,
    exact_target_bit_budget,
    format_q,
    parse_exact_rational_str,
    q_evaluate_apriori_certificate,
    reject_duplicate_keys,
    reject_json_constant,
    sha256_hex,
)

ALLOWED_APRIORI_CERT_KEYS = frozenset({
    "certificate_mode",
    "scale_denom",
    "n_cal",
    "k_max",
    "shrinkage_scaled",
    "lambdas_scaled",
    "epsilons_scaled",
    "cal_rms_scaled",
    "computed_bounds_scaled",
    "final_bound_scaled",
    "apriori_budget_rms_scaled",
    "cone_directions",
    "cone_bound_scaled",
    "cone_budget_scaled",
    "base_cal_final_rms_scaled",
    "base_safe_cal_rms_scaled",
    "wishart_lhs",
    "wishart_threshold",
    "wishart_ok",
    "cal_all_layers_le",
    "budget_ok",
    "cone_ok",
    "bits_ok",
    "overfit_obstruction",
    "apriori_accepted",
    "exact_final_bound_q",
})

CERT_CORE_KEYS = (
    "schema",
    "compiler_version",
    "model_id",
    "mode",
    "bits",
    "seed",
    "lambda_tgt_scaled",
    "lambda_safe_scaled",
    "total_weights",
    "total_compiled_bits",
    "expected_bit_budget",
    "effective_bpw_q",
    "uncounted_metadata_bits",
    "weights_sha256",
    "calibration_tokens_sha256",
    "apriori_cal_cert",
)

ALLOWED_CERT_TOP_KEYS = frozenset({
    *CERT_CORE_KEYS,
    "cert_core_sha256",
    "lean_cert_file",
    "lean_cert_sha256",
    "lean_toolchain",
    "lean_theorem_count",
    "lean_theorem_names",
    "lake_project_sha256",
    "payload_sha256",
})

REQUIRED_LAKE_FILES = (
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    f"{VERIFY_AXIOMS_MODULE}.lean",
)

LAKEFILE_ALLOWED_TOP_KEYS = frozenset({"name", "version", "defaultTargets", "lean_lib"})
LAKEFILE_ALLOWED_LIB_KEYS = frozenset({"name"})

EVAL_PEEK_TOKENS = ("eval", "x_eval", "heldout", "test_rms", "test_ppl")

Q_ALLOWED_MATH_NAMES = frozenset({"gcd", "isqrt", "lcm", "comb", "factorial"})
Q_ORACLE_ALLOWED_MODULES = frozenset({
    "__future__", "argparse", "fractions", "hashlib", "json", "math", "sys", "typing",
})
Q_EMITTER_ALLOWED_MODULES = frozenset({
    "__future__", "argparse", "json", "os", "pathlib", "re", "subprocess", "sys", "tempfile", "typing",
    "pcwsc.oracle",
})
Q_ORACLE_ALLOWED_FROM: dict[str, frozenset[str]] = {
    "__future__": frozenset({"annotations"}),
    "argparse": frozenset({"ArgumentParser"}),
    "fractions": frozenset({"Fraction"}),
    "hashlib": frozenset({"sha256"}),
    "json": frozenset({"dumps"}),
    "math": Q_ALLOWED_MATH_NAMES,
    "sys": frozenset({"stdout"}),
    "typing": frozenset({"Any", "Callable", "Dict", "List", "Optional", "Sequence", "Set", "Tuple", "Union"}),
}
Q_ORACLE_EXPORTS = frozenset({
    "SCALE_DENOM", "MAX_SHRINKAGE_SCALED", "MAX_RATIONAL_STR_LEN", "MAX_RATIONAL_EXP",
    "HAD163_MASKS", "OracleError",
    "require", "require_strict_int", "require_nonneg_int", "require_pos_int", "require_fraction",
    "q_div", "reject_duplicate_keys", "reject_json_constant", "parse_exact_rational_str",
    "format_q", "scaled_ceil_int", "scaled_floor_int", "canonical_json_bytes",
    "sha256_hex", "digest_words_u32", "build_had163_int", "verify_had163_orthogonality",
    "exact_layer_bits", "exact_target_bit_budget", "exact_effective_bpw",
    "q_telescopic_bounds_scaled", "q_telescopic_exact", "q_telescopic_closed_form",
    "q_evaluate_apriori_certificate", "run_exact_q_oracle_suite",
})
Q_EMITTER_ALLOWED_FROM: dict[str, frozenset[str]] = {
    **Q_ORACLE_ALLOWED_FROM,
    "json": frozenset({"dumps"}),
    "os": frozenset({"access", "X_OK", "environ", "path", "pathsep"}),
    "os.path": frozenset({"abspath", "dirname", "isfile", "join"}),
    "pathlib": frozenset({"Path"}),
    "re": frozenset({"compile", "findall", "match", "search", "split", "sub", "MULTILINE"}),
    "subprocess": frozenset({"run"}),
    "tempfile": frozenset({"TemporaryDirectory"}),
    "pcwsc.oracle": Q_ORACLE_EXPORTS,
}

Q_BANNED_BUILTINS = frozenset({
    "float", "complex", "round", "divmod", "pow", "eval", "exec", "compile",
    "__import__", "__builtins__", "__loader__", "__spec__", "__cached__", "__package__",
    "globals", "locals", "vars", "getattr", "setattr",
    "delattr", "dir", "breakpoint", "open", "input", "exit", "quit",
    "attrgetter", "memoryview", "format", "Formatter", "Template", "JSONDecoder",
})

Q_BANNED_ATTRS = frozenset({
    "__float__", "__truediv__", "__rtruediv__", "__itruediv__",
    "__pow__", "__rpow__", "__ipow__",
    "__mod__", "__rmod__", "__imod__",
    "__globals__", "__builtins__", "__subclasses__",
    "__class__", "__base__", "__bases__", "__mro__", "__dict__",
    "__getattribute__", "__reduce__", "__reduce_ex__", "__new__",
    "__loader__", "__spec__", "__import__", "__code__", "__closure__",
    "__func__", "__self__", "__wrapped__",
    "attrgetter", "truediv", "from_float", "from_decimal",
    "format", "format_map", "vformat",
    "read_text", "write_text",
    "system", "popen", "lchmod", "copy", "copy_into", "move", "move_into",
    "symlink_to", "hardlink_to", "unlink", "rmdir",
    "stat", "lstat", "fstat", "statvfs", "fstatvfs",
    "getmtime", "getatime", "getctime", "getsize",
    "scandir", "walk", "iterdir", "glob", "rglob",
    "touch", "chmod", "chown", "rename", "replace", "open", "fdopen",
    "readlink", "samefile", "exists", "is_dir", "is_symlink",
    "spawnl", "spawnle", "spawnlp", "spawnlpe", "spawnv", "spawnve", "spawnvp", "spawnvpe",
    "execl", "execle", "execlp", "execlpe", "execv", "execve", "execvp", "execvpe",
    "JSONDecoder", "raw_decode",
})

Q_ORACLE_ONLY_BANNED_ATTRS = frozenset({
    "read_bytes", "write_bytes", "mkdir", "rmdir",
})

BANNED_LEAN_TOKENS = (
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "partial",
    "constant",
    "mutual",
    "opaque",
    "unsafe",
    "extern",
    "implemented_by",
    "initialize",
    "builtin_initialize",
    "macro",
    "macro_rules",
    "elab",
    "elab_rules",
    "syntax",
    "declare_syntax_cat",
    "set_option",
    "attribute",
    "instance",
    "export",
    "notation",
    "variable",
    "include",
    "private",
    "protected",
    "noncomputable",
    "open",
    "local",
    "scoped",
    "omega",
    "decide",
    "native_decide",
    "bv_decide",
    "bv_check",
    "simp",
    "simp_all",
    "dsimp",
    "grind",
    "Classical",
    "choice",
    "propext",
    "Quot",
    "Lean",
    "ofReduceBool",
    "ofReduceNat",
    "run_cmd",
    "run_elab",
    "dbg_trace",
    "addDecl",
    "import",
)


class VerificationError(RuntimeError):
    """Fail-closed verification error (immune to python -O)."""


def v_require(cond: bool, code: str, msg: str) -> None:
    if cond is not True:
        raise VerificationError(f"[{code}] {msg}")


def parse_float_finite_strict(token: str) -> float:
    """Fail-closed JSON float parser rejecting NaN/Inf, overflow, underflow, and -0.0."""
    v_require(type(token) is str and 0 < len(token) <= 256 and token.isascii(), "JSON_BAD_FLOAT", f"Invalid float token {token!r}")
    val = float(token)
    v_require(math.isfinite(val), "JSON_FLOAT_OVERFLOW", f"Non-finite float token {token!r}")
    if val == 0.0:
        v_require(math.copysign(1.0, val) > 0.0, "JSON_NEG_ZERO", f"Negative zero float {token!r}")
        mantissa = token.lower().split("e", 1)[0].lstrip("+-")
        has_nonzero_digit = any(ch in "123456789" for ch in mantissa)
        v_require(not has_nonzero_digit, "JSON_FLOAT_UNDERFLOW", f"Underflowed float token {token!r}")
    return val


def _open_dir_nofollow(dir_path: Path) -> int:
    """Walk every path segment from `/` with O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC (refuses symlinked ancestors)."""
    abs_str = os.path.abspath(str(dir_path))
    parts = [p for p in Path(abs_str).parts if p not in ("", "/")]
    dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC
    step_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    try:
        cur_fd = os.open("/", dir_flags)
    except OSError as exc:
        raise VerificationError(f"[DIR_OPEN_FAIL] Cannot open root directory: {exc}") from exc
    try:
        for seg in parts:
            try:
                nxt_fd = os.open(seg, step_flags, dir_fd=cur_fd)
            except OSError as exc:
                raise VerificationError(
                    f"[SYMLINK_ANCESTOR_REFUSED] Refused directory segment {seg!r} in {abs_str}: {exc}"
                ) from exc
            os.close(cur_fd)
            cur_fd = nxt_fd
        st = os.fstat(cur_fd)
        v_require(stat.S_ISDIR(st.st_mode), "NOT_A_DIRECTORY", f"Not a directory: {abs_str}")
        return cur_fd
    except Exception:
        os.close(cur_fd)
        raise


def _read_regular_file_bytes(path: Path) -> bytes:
    """Fail-closed ancestor O_DIRECTORY|O_NOFOLLOW walk + O_RDONLY|O_NOFOLLOW|O_NONBLOCK + fstat(S_ISREG)."""
    abs_p = Path(os.path.abspath(str(path)))
    v_require(abs_p.name not in ("", ".", ".."), "FILE_BAD_NAME", f"Invalid file path: {path}")
    parent_fd = _open_dir_nofollow(abs_p.parent)
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
    fd: int | None = None
    try:
        try:
            fd = os.open(abs_p.name, flags, dir_fd=parent_fd)
        except OSError as exc:
            raise VerificationError(f"[FILE_OPEN_FAIL] Cannot open regular non-symlink file {path}: {exc}") from exc
        st = os.fstat(fd)
        v_require(stat.S_ISREG(st.st_mode), "FILE_NOT_REGULAR", f"Not a regular file: {path}")
        chunks: list[bytes] = []
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        return b"".join(chunks)
    finally:
        if fd is not None:
            os.close(fd)
        os.close(parent_fd)


def load_strict_json_file(path: Path, *, exact_q: bool = False) -> dict[str, Any]:
    """Load an LF-only UTF-8 JSON object with strict duplicate/constant/float guards."""
    raw = _read_regular_file_bytes(path)
    v_require(b"\r" not in raw, "CRLF_FOUND", f"CR byte found in {path}")
    text = raw.decode("utf-8")
    obj = json.loads(
        text,
        object_pairs_hook=reject_duplicate_keys,
        parse_float=parse_exact_rational_str if exact_q else parse_float_finite_strict,
        parse_constant=reject_json_constant,
    )
    v_require(type(obj) is dict, "JSON_NOT_DICT", f"Expected JSON object in {path}")
    return obj


def strict_json_eq(a: Any, b: Any) -> bool:
    """Strict type-preserving JSON equality (never equates True==1 or -0.0==0.0)."""
    if type(a) is not type(b):
        return False
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if type(a) is dict:
        if set(a.keys()) != set(b.keys()):
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b))
    return a == b


def _check_block_dup_defs(stmts: list[ast.stmt], path_str: str) -> None:
    """Recursively check for duplicate function/class definitions and builtin shadowing."""
    seen_defs: set[str] = set()
    try_star_cls = getattr(ast, "TryStar", None)
    type_alias_cls = getattr(ast, "TypeAlias", None)
    for stmt in stmts:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            v_require(stmt.name not in seen_defs, "AST_DUP_DEF", f"Duplicate def {stmt.name!r} in {path_str}")
            v_require(stmt.name not in Q_BANNED_BUILTINS, "AST_SHADOW_BUILTIN", f"Shadowed builtin {stmt.name!r} in {path_str}")
            seen_defs.add(stmt.name)
            _check_block_dup_defs(stmt.body, path_str)
        elif type_alias_cls is not None and isinstance(stmt, type_alias_cls):
            tname = stmt.name.id if isinstance(stmt.name, ast.Name) else ""
            v_require(tname not in seen_defs, "AST_DUP_DEF", f"Duplicate type alias {tname!r} in {path_str}")
            v_require(tname not in Q_BANNED_BUILTINS, "AST_SHADOW_BUILTIN", f"Shadowed builtin {tname!r} in {path_str}")
            seen_defs.add(tname)
        elif isinstance(stmt, ast.If):
            _check_block_dup_defs(stmt.body, path_str)
            _check_block_dup_defs(stmt.orelse, path_str)
        elif isinstance(stmt, (ast.For, ast.AsyncFor, ast.While)):
            _check_block_dup_defs(stmt.body, path_str)
            _check_block_dup_defs(stmt.orelse, path_str)
        elif isinstance(stmt, (ast.With, ast.AsyncWith)):
            _check_block_dup_defs(stmt.body, path_str)
        elif isinstance(stmt, ast.Try) or (try_star_cls is not None and isinstance(stmt, try_star_cls)):
            _check_block_dup_defs(stmt.body, path_str)
            for h in stmt.handlers:
                _check_block_dup_defs(h.body, path_str)
            _check_block_dup_defs(stmt.orelse, path_str)
            _check_block_dup_defs(stmt.finalbody, path_str)
        elif isinstance(stmt, ast.Match):
            for case in stmt.cases:
                _check_block_dup_defs(case.body, path_str)


def _attr_chain(node: ast.Attribute) -> list[str]:
    parts = [node.attr]
    cur: ast.expr = node.value
    while isinstance(cur, ast.Attribute):
        parts.append(cur.attr)
        cur = cur.value
    if isinstance(cur, ast.Name):
        parts.append(cur.id)
    parts.reverse()
    return parts


def audit_pure_q_ast(file_path: Path, profile: str = "oracle") -> dict[str, Any]:
    """Full ast.walk(tree) pure-Q AST security audit (oracle or emitter profile)."""
    v_require(profile in ("oracle", "emitter"), "BAD_AST_PROFILE", f"Unknown AST profile {profile!r}")
    raw = _read_regular_file_bytes(file_path)
    v_require(b"\r" not in raw, "CRLF_FOUND", f"CR byte found in {file_path}")
    src = raw.decode("utf-8")
    tree = ast.parse(src, filename=str(file_path))

    allowed_mods = Q_ORACLE_ALLOWED_MODULES if profile == "oracle" else Q_EMITTER_ALLOWED_MODULES
    allowed_from = Q_ORACLE_ALLOWED_FROM if profile == "oracle" else Q_EMITTER_ALLOWED_FROM
    banned_attrs = Q_BANNED_ATTRS | (Q_ORACLE_ONLY_BANNED_ATTRS if profile == "oracle" else frozenset())
    top_stmts = set(id(s) for s in tree.body)

    _check_block_dup_defs(tree.body, str(file_path))

    # Build child -> parent map and collect imported top-level module bindings
    parent_map: dict[int, ast.AST] = {}
    imported_mod_roots: set[str] = set()
    imported_json_dumps = False
    for parent in ast.walk(tree):
        for child in ast.iter_child_nodes(parent):
            parent_map[id(child)] = parent
        if isinstance(parent, ast.Import):
            for alias in parent.names:
                imported_mod_roots.add(alias.name.split(".", 1)[0])
        elif isinstance(parent, ast.ImportFrom) and parent.module == "json":
            for alias in parent.names:
                if alias.name == "dumps":
                    imported_json_dumps = True

    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        # Zero bare asserts
        v_require(not isinstance(node, ast.Assert), "AST_BARE_ASSERT", f"Bare assert forbidden in {file_path}")

        # No local imports (imports only at module top level)
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            v_require(id(node) in top_stmts, "AST_LOCAL_IMPORT", f"Non-top-level import in {file_path}")

        if isinstance(node, ast.Import):
            for alias in node.names:
                v_require(alias.name in allowed_mods, "AST_FORBIDDEN_IMPORT", f"Disallowed import {alias.name!r} in {file_path}")
                v_require(
                    alias.asname is None,
                    "AST_IMPORT_ALIAS_FORBIDDEN",
                    f"Import alias {alias.name!r} as {alias.asname!r} forbidden in pure-Q {file_path}",
                )

        elif isinstance(node, ast.ImportFrom):
            v_require(node.level == 0 and node.module is not None, "AST_REL_IMPORT", f"Relative import forbidden in {file_path}")
            mod_name = node.module
            for alias in node.names:
                # Ban bare `from json import loads` explicitly before generic allowlist check
                if mod_name == "json" and alias.name == "loads":
                    raise VerificationError(
                        f"[AST_DIRECT_JSON_LOADS] Use json.loads with strict hooks, not from json import loads in {file_path}"
                    )
                v_require(
                    alias.asname is None,
                    "AST_IMPORT_ALIAS_FORBIDDEN",
                    f"Import alias {mod_name}.{alias.name} as {alias.asname!r} forbidden in pure-Q {file_path}",
                )
            v_require(mod_name in allowed_from, "AST_FORBIDDEN_FROM_MOD", f"Disallowed from-import module {mod_name!r} in {file_path}")
            allowed_names = allowed_from[mod_name]
            for alias in node.names:
                v_require(alias.name != "*", "AST_STAR_IMPORT", f"Star import forbidden in {file_path}")
                v_require(alias.name in allowed_names, "AST_FORBIDDEN_FROM_NAME", f"Disallowed import {mod_name}.{alias.name} in {file_path}")

        elif isinstance(node, ast.Constant):
            v_require(type(node.value) not in (float, complex), "AST_FLOAT_LITERAL", f"Float/complex literal forbidden in {file_path}")

        elif isinstance(node, ast.BinOp):
            v_require(not isinstance(node.op, ast.Div), "AST_TRUE_DIV", f"True division `/` forbidden in pure-Q {file_path}")
            v_require(not isinstance(node.op, ast.Mod), "AST_MOD_FORBIDDEN", f"Modulo / `%` formatting forbidden in pure-Q {file_path}")
            if isinstance(node.op, ast.Pow):
                v_require(
                    isinstance(node.right, ast.Constant) and type(node.right.value) is int and node.right.value >= 0,
                    "AST_BAD_POW",
                    f"Non-constant or negative power forbidden in {file_path}",
                )

        elif isinstance(node, ast.AugAssign):
            v_require(
                not isinstance(node.op, (ast.Div, ast.Pow, ast.Mod)),
                "AST_BAD_AUGASSIGN",
                f"AugAssign /=, **=, or %= forbidden in {file_path}",
            )

        elif isinstance(node, ast.FormattedValue):
            v_require(
                node.format_spec is None,
                "AST_FSTRING_FORMAT_SPEC",
                f"f-string format_spec forbidden in pure-Q {file_path}",
            )

        elif isinstance(node, ast.Name):
            v_require(node.id not in Q_BANNED_BUILTINS, "AST_BANNED_BUILTIN", f"Banned builtin/name {node.id!r} in {file_path}")
            if node.id in imported_mod_roots:
                parent = parent_map.get(id(node))
                is_direct_attr_base = isinstance(parent, ast.Attribute) and parent.value is node
                v_require(
                    is_direct_attr_base,
                    "AST_MODULE_ALIAS_FORBIDDEN",
                    f"Imported module {node.id!r} cannot be aliased or passed as a value in {file_path}",
                )

        elif isinstance(node, ast.Attribute):
            v_require(node.attr not in banned_attrs, "AST_BANNED_ATTR", f"Banned attribute {node.attr!r} in {file_path}")
            chain = _attr_chain(node)
            if len(chain) >= 2 and chain[0] == "math":
                v_require(chain[1] in Q_ALLOWED_MATH_NAMES, "AST_BAD_MATH_ATTR", f"Disallowed math.{chain[1]} in {file_path}")

        elif isinstance(node, ast.MatchAs):
            if node.name is not None:
                v_require(node.name not in Q_BANNED_BUILTINS, "AST_MATCHAS_SHADOW", f"MatchAs shadow {node.name!r}")

        elif isinstance(node, ast.Call):
            if imported_json_dumps and isinstance(node.func, ast.Name) and node.func.id == "dumps":
                kw_map = {kw.arg: kw.value for kw in node.keywords}
                v_require(None not in kw_map, "AST_JSON_UNPACK", f"No **kwargs in dumps in {file_path}")
                allow_nan_node = kw_map.get("allow_nan")
                v_require(
                    isinstance(allow_nan_node, ast.Constant) and allow_nan_node.value is False,
                    "AST_JSON_ALLOW_NAN",
                    f"dumps must set allow_nan=False in {file_path}",
                )
            elif isinstance(node.func, ast.Attribute):
                chain = _attr_chain(node.func)
                if len(chain) == 2 and chain[0] == "json" and chain[1] == "dumps":
                    kw_map = {kw.arg: kw.value for kw in node.keywords}
                    v_require(None not in kw_map, "AST_JSON_UNPACK", f"No **kwargs in json.dumps in {file_path}")
                    allow_nan_node = kw_map.get("allow_nan")
                    v_require(
                        isinstance(allow_nan_node, ast.Constant) and allow_nan_node.value is False,
                        "AST_JSON_ALLOW_NAN",
                        f"json.dumps must set allow_nan=False in {file_path}",
                    )
                elif len(chain) == 2 and chain[0] == "json" and chain[1] == "loads":
                    v_require(profile == "emitter", "AST_ORACLE_JSON_LOADS", f"json.loads forbidden in oracle {file_path}")
                    kw_map = {kw.arg: kw.value for kw in node.keywords}
                    v_require(None not in kw_map, "AST_JSON_UNPACK", f"No **kwargs in json.loads in {file_path}")
                    for req_kw in ("object_pairs_hook", "parse_float", "parse_constant"):
                        v_require(req_kw in kw_map, "AST_JSON_MISSING_HOOK", f"json.loads missing {req_kw} in {file_path}")
                        val_node = kw_map[req_kw]
                        v_require(
                            not (isinstance(val_node, ast.Constant) and val_node.value is None),
                            "AST_JSON_NULL_HOOK",
                            f"json.loads {req_kw}=None forbidden in {file_path}",
                        )
                    v_require("parse_int" not in kw_map, "AST_JSON_PARSE_INT", f"Unexpected parse_int in {file_path}")

    return {
        "file": str(file_path.name),
        "profile": profile,
        "ast_nodes_audited": node_count,
        "pure_q_ast_ok": True,
    }


def _scan_interp_string_segment(src: str, start: int, out: list[str], interp_stack: list[int]) -> int:
    """Scan inside an interpolated Lean string `ident!"..."` until `{` (pushing code mode) or closing `"`."""
    n = len(src)
    i = start
    while i < n:
        ch = src[i]
        if ch == "\\" and i + 1 < n:
            out.append("  ")
            i += 2
            continue
        if ch == "{":
            interp_stack.append(1)
            out.append(" ")
            return i + 1
        if ch == '"':
            out.append(" ")
            return i + 1
        out.append("\n" if ch == "\n" else " ")
        i += 1
    raise VerificationError("[LEAN_UNCLOSED_STR] Unclosed interpolated string literal")


def clean_lean_source_with_meta(src: str) -> tuple[str, dict[str, Any]]:
    """Character-by-character Lean 4.36.0 lexer stripping nested block comments, line comments,
    raw strings (r\"...\", r#\"...\"#), standard strings, and char literals while keeping
    code inside interpolated strings `ident!\"...{expr}...\"` EXPOSED via interp_stack."""
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    interp_stack: list[int] = []
    interp_str_count = 0

    while i < n:
        ch = src[i]
        # Inside nested block comment /- ... -/
        if block_depth > 0:
            if ch == "/" and i + 1 < n and src[i + 1] == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and i + 1 < n and src[i + 1] == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        # Maintain nested brace depth when inside interpolated string `{...}` expression
        if interp_stack:
            if ch == "{":
                interp_stack[-1] += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                interp_stack[-1] -= 1
                out.append(" ")
                i += 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    i = _scan_interp_string_segment(src, i, out, interp_stack)
                continue

        # Start of nested block comment
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        # Line comment --
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Interpolated string `ident! "..."` (whitespace-insensitive around `!`)
        if ch.isalpha() or ch == "_":
            prev_is_ident = i > 0 and (src[i - 1].isalnum() or src[i - 1] in ("_", "'"))
            if not prev_is_ident:
                j = i
                while j < n and (src[j].isalnum() or src[j] in ("_", "'")):
                    j += 1
                k = j
                while k < n and src[k] in (" ", "\t"):
                    k += 1
                if k < n and src[k] == "!":
                    m = k + 1
                    while m < n and src[m] in (" ", "\t"):
                        m += 1
                    if m < n and src[m] == '"':
                        interp_str_count += 1
                        out.append(" " * (m + 1 - i))
                        i = _scan_interp_string_segment(src, m + 1, out, interp_stack)
                        continue

        # Raw string r"..." or r#"..."#
        if ch == "r" and i + 1 < n and src[i + 1] in ('"', "#"):
            prev_is_ident = i > 0 and (src[i - 1].isalnum() or src[i - 1] in ("_", "'"))
            if not prev_is_ident:
                j = i + 1
                hashes = 0
                while j < n and src[j] == "#":
                    hashes += 1
                    j += 1
                if j < n and src[j] == '"':
                    j += 1
                    closed = False
                    while j < n:
                        if src[j] == '"':
                            k = j + 1
                            matched = 0
                            while k < n and matched < hashes and src[k] == "#":
                                matched += 1
                                k += 1
                            if matched == hashes:
                                j = k
                                closed = True
                                break
                        j += 1
                    v_require(closed, "LEAN_UNCLOSED_RAW_STR", "Unclosed raw string literal")
                    out.append(" " * (j - i))
                    i = j
                    continue

        # Standard string literal "..."
        if ch == '"':
            j = i + 1
            closed = False
            while j < n:
                if src[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if src[j] == '"':
                    j += 1
                    closed = True
                    break
                j += 1
            v_require(closed, "LEAN_UNCLOSED_STR", "Unclosed string literal")
            out.append(" " * (j - i))
            i = j
            continue

        # Char literal '...' (distinguish from identifier prime suffix like h')
        if ch == "'":
            prev_is_ident = i > 0 and (src[i - 1].isalnum() or src[i - 1] in ("_", "'"))
            if not prev_is_ident:
                if i + 2 < n and src[i + 1] == "\\":
                    j = i + 3
                    if j < n and src[j] == "'":
                        out.append(" " * (j + 1 - i))
                        i = j + 1
                        continue
                elif i + 2 < n and src[i + 1] != "\n" and src[i + 2] == "'":
                    out.append("   ")
                    i += 3
                    continue

        out.append(ch)
        i += 1

    v_require(block_depth == 0, "LEAN_UNCLOSED_COMMENT", "Unclosed /- block comment")
    v_require(len(interp_stack) == 0, "LEAN_UNCLOSED_STR", "Unclosed interpolated string expression")
    return "".join(out), {"interp_str_count": interp_str_count}


def clean_lean_source(src: str) -> str:
    """Return lexer-cleaned Lean 4.36.0 source."""
    cleaned, _ = clean_lean_source_with_meta(src)
    return cleaned


def audit_lean_cert_static(lean_path: Path, expected_theorems: list[str]) -> dict[str, Any]:
    """Static Pure-Init Lean 4.36.0 audit over lexer-cleaned source."""
    raw = _read_regular_file_bytes(lean_path)
    v_require(b"\r" not in raw, "CRLF_FOUND", f"CR byte found in {lean_path}")
    src = raw.decode("utf-8")

    # Reject invisible Unicode Cf characters
    for idx, ch in enumerate(src):
        cat = unicodedata.category(ch)
        v_require(cat != "Cf", "LEAN_HIDDEN_UNICODE", f"Hidden Unicode Cf char U+{ord(ch):04X} at offset {idx}")

    cleaned, lex_meta = clean_lean_source_with_meta(src)

    # Reject @[...] attributes, compiler directives, guillemets, strict-implicit binders, and multi-decl `;`
    v_require("@[" not in cleaned, "LEAN_ATTRIBUTE_FORBIDDEN", "Attribute @[...] forbidden in Lean cert")
    dir_match = re.search(r"#(?:eval|print|check|reduce|synth|guard)\b", cleaned)
    v_require(dir_match is None, "LEAN_DIRECTIVE_FORBIDDEN", f"Directive {dir_match.group(0) if dir_match else ''} forbidden in Lean cert")
    for bad_syn in ("«", "»", "⦃", "⦄", "{{", "}}", ";"):
        v_require(bad_syn not in cleaned, "LEAN_FORBIDDEN_SYNTAX", f"Forbidden syntax {bad_syn!r} in Lean cert")

    # Word-boundary scan for all banned Lean tokens on cleaned source (runs BEFORE interp_str rejection so s!"{sorry}" reports LEAN_BANNED_TOKEN!)
    for tok in BANNED_LEAN_TOKENS:
        if re.search(rf"(?<![A-Za-z0-9_']){re.escape(tok)}(?![A-Za-z0-9_'])", cleaned):
            raise VerificationError(f"[LEAN_BANNED_TOKEN] Forbidden Lean token {tok!r} in {lean_path.name}")

    # Pure-Init certificates must not use interpolated strings at all
    v_require(
        lex_meta["interp_str_count"] == 0,
        "LEAN_INTERP_STR_FORBIDDEN",
        f"Interpolated strings forbidden in Pure-Init cert {lean_path.name}",
    )

    # Reject indented theorem declarations (must be top-level column 0)
    v_require(
        re.search(r"^[ \t]+theorem\b", cleaned, flags=re.MULTILINE) is None,
        "LEAN_INDENTED_THEOREM",
        "Indented theorem declaration forbidden in Lean cert",
    )

    # Verify exact public theorem list and no duplicate theorem names
    found_theorems = re.findall(r"^[ \t]*theorem\s+([A-Za-z0-9_']+)", cleaned, flags=re.MULTILINE)
    v_require(len(found_theorems) == len(set(found_theorems)), "LEAN_DUP_THEOREM", "Duplicate theorem name in Lean cert")
    v_require(
        found_theorems == expected_theorems,
        "LEAN_THEOREM_SET_MISMATCH",
        f"Theorem mismatch: found {len(found_theorems)}, expected {len(expected_theorems)}",
    )
    v_require(f"namespace {LEAN_NAMESPACE}" in cleaned and f"end {LEAN_NAMESPACE}" in cleaned, "LEAN_NAMESPACE_MISMATCH", "Namespace mismatch")

    return {
        "lean_file": lean_path.name,
        "static_lean_ok": True,
        "theorems_found": len(found_theorems),
        "banned_tokens_found": 0,
    }


def audit_standalone_lake_project(
    bundle_dir: Path,
    expected_theorems: list[str],
    expected_lake_hashes: dict[str, str],
) -> dict[str, Any]:
    """Validate whitelisted standalone Lake project files inside bundle_dir (zero external packages)."""
    v_require(type(expected_lake_hashes) is dict, "LAKE_HASHES_TYPE", "lake_project_sha256 must be dict")
    v_require(set(expected_lake_hashes.keys()) == set(REQUIRED_LAKE_FILES), "LAKE_FILE_SET", "Missing Lake project hash entries")

    expected_contents = render_standalone_lake_files(expected_theorems)
    verified_hashes: dict[str, str] = {}
    for fname in REQUIRED_LAKE_FILES:
        fpath = bundle_dir / fname
        raw = _read_regular_file_bytes(fpath)
        v_require(b"\r" not in raw, "CRLF_FOUND", f"CR byte found in {fname}")
        digest = sha256_hex(raw)
        v_require(
            digest == expected_lake_hashes[fname],
            "ERR_LAKE_FILE_SHA_MISMATCH",
            f"SHA-256 mismatch for Lake project file {fname}",
        )
        v_require(
            raw == expected_contents[fname].encode("utf-8"),
            "ERR_LAKE_FILE_CONTENT_MISMATCH",
            f"Lake project file {fname} differs from canonical Pure-Init template",
        )
        verified_hashes[fname] = digest

    # Explicit structural whitelist validation on lakefile.toml and lake-manifest.json
    lakefile_obj = tomllib.loads(_read_regular_file_bytes(bundle_dir / "lakefile.toml").decode("utf-8"))
    v_require(type(lakefile_obj) is dict, "LAKEFILE_TYPE", "lakefile.toml must parse to dict")
    v_require(
        set(lakefile_obj.keys()) == LAKEFILE_ALLOWED_TOP_KEYS,
        "LAKEFILE_KEY_WHITELIST",
        f"Unexpected keys in lakefile.toml: {sorted(lakefile_obj.keys())}",
    )
    v_require(
        lakefile_obj["defaultTargets"] == [LEAN_NAMESPACE, VERIFY_AXIOMS_MODULE],
        "LAKEFILE_TARGETS",
        "Unexpected defaultTargets in lakefile.toml",
    )
    libs = lakefile_obj["lean_lib"]
    v_require(type(libs) is list and len(libs) == 2, "LAKEFILE_LIBS", "Expected 2 lean_lib entries")
    for lib in libs:
        v_require(type(lib) is dict and set(lib.keys()) == LAKEFILE_ALLOWED_LIB_KEYS, "LAKEFILE_LIB_KEYS", "Disallowed key in [[lean_lib]]")
    v_require(
        [lib["name"] for lib in libs] == [LEAN_NAMESPACE, VERIFY_AXIOMS_MODULE],
        "LAKEFILE_LIB_NAMES",
        "Unexpected lean_lib names",
    )

    manifest = load_strict_json_file(bundle_dir / "lake-manifest.json", exact_q=True)
    v_require(
        type(manifest.get("packages")) is list and len(manifest["packages"]) == 0,
        "LAKE_MANIFEST_PACKAGES_NONEMPTY",
        "Standalone Pure-Init Lake project must have 0 external packages",
    )

    toolchain = _read_regular_file_bytes(bundle_dir / "lean-toolchain").decode("utf-8").strip()
    v_require(toolchain == LEAN_TOOLCHAIN, "BAD_LEAN_TOOLCHAIN", f"Expected {LEAN_TOOLCHAIN}, got {toolchain!r}")

    return {
        "lake_project_ok": True,
        "lake_packages_count": 0,
        "lakefile_keys_whitelisted": True,
        "verified_hashes": verified_hashes,
    }


def _scan_no_eval_peeking(obj: Any, path_prefix: str = "") -> None:
    """Recursively reject any key suggesting evaluation data peeking inside apriori_cal_cert."""
    if type(obj) is dict:
        for k, v in obj.items():
            kl = k.lower()
            for tok in EVAL_PEEK_TOKENS:
                v_require(
                    tok not in kl,
                    "ERR_EVAL_PEEKING_FORBIDDEN",
                    f"Forbidden evaluation key {k!r} at {path_prefix or 'apriori_cal_cert'}",
                )
            _scan_no_eval_peeking(v, f"{path_prefix}.{k}" if path_prefix else k)
    elif type(obj) is list:
        for idx, item in enumerate(obj):
            _scan_no_eval_peeking(item, f"{path_prefix}[{idx}]")


def _verify_weights_pack_cross_checks(weights_doc: dict[str, Any], cert_doc: dict[str, Any]) -> None:
    """Fail-closed full metadata, tensor-hash, and bit-accounting cross-checks between weights_pack and certificate."""
    for shared_k in (
        "model_id",
        "mode",
        "bits",
        "seed",
        "total_weights",
        "total_compiled_bits",
        "effective_bpw_q",
        "uncounted_metadata_bits",
        "calibration_tokens_sha256",
    ):
        v_require(shared_k in weights_doc, "ERR_WEIGHTS_MISSING_KEY", f"weights_pack.json missing {shared_k!r}")
        v_require(
            strict_json_eq(weights_doc[shared_k], cert_doc[shared_k]),
            "ERR_WEIGHTS_CERT_MISMATCH",
            f"weights_pack.{shared_k} disagrees with certificate.{shared_k}",
        )

    v_require(
        weights_doc["uncounted_metadata_bits"] == 0 and cert_doc["uncounted_metadata_bits"] == 0,
        "ERR_UNCOUNTED_BITS",
        "Non-zero uncounted metadata bits",
    )
    cal_sha = cert_doc["calibration_tokens_sha256"]
    v_require(
        type(cal_sha) is str and len(cal_sha) == 64 and all(c in "0123456789abcdef" for c in cal_sha),
        "ERR_BAD_CAL_SHA",
        "Invalid calibration_tokens_sha256",
    )

    layers = weights_doc.get("layers")
    ap = cert_doc["apriori_cal_cert"]
    v_require(type(layers) is list and len(layers) > 0, "ERR_WEIGHTS_LAYERS", "weights_pack.layers must be non-empty list")
    v_require(
        len(layers) == len(ap["cal_rms_scaled"]),
        "ERR_NUM_LAYERS_MISMATCH",
        f"weights_pack layers ({len(layers)}) != certificate depth ({len(ap['cal_rms_scaled'])})",
    )
    v_require(
        weights_doc.get("num_layers") == len(layers),
        "ERR_WEIGHTS_NUM_LAYERS",
        "weights_pack.num_layers disagrees with len(layers)",
    )

    sum_weights = 0
    sum_bits = 0
    layer_shapes: list[tuple[int, int]] = []
    rolling_entries: list[dict[str, Any]] = []
    target_bits = cert_doc["bits"]

    for l_rec in layers:
        v_require(type(l_rec) is dict, "ERR_LAYER_REC_TYPE", "Layer record must be dict")
        proj_keys = [k for k in ("o_proj", "out_proj", "attn_out_proj", "down_proj") if k in l_rec]
        v_require(len(proj_keys) == 2 and "down_proj" in proj_keys, "ERR_LAYER_PROJS", f"Unexpected layer projections {proj_keys}")
        for pname in sorted(proj_keys):
            prec = l_rec[pname]
            v_require(type(prec) is dict, "ERR_PROJ_REC_TYPE", f"Projection {pname} must be dict")
            shp = prec["shape"]
            v_require(
                type(shp) is list and len(shp) == 2 and type(shp[0]) is int and type(shp[1]) is int and shp[0] > 0 and shp[1] > 0,
                "ERR_PROJ_SHAPE",
                f"Invalid shape {shp!r}",
            )
            m_out, k_in = shp[0], shp[1]
            p_bits = prec["bits"]
            v_require(type(p_bits) is int and p_bits == target_bits, "ERR_PROJ_BITS", f"Projection bits {p_bits} != {target_bits}")
            scale_bits = prec.get("scale_bits", 16)
            side_bits = prec.get("side_bits", 0)
            v_require(type(scale_bits) is int and type(side_bits) is int, "ERR_PROJ_META_BITS", "Invalid scale/side bits")
            recomp_bits = exact_layer_bits(m_out, k_in, p_bits, scale_bits=scale_bits, side_bits=side_bits)
            v_require(prec["stored_bits"] == recomp_bits, "ERR_PROJ_STORED_BITS", f"stored_bits mismatch on {pname}")
            sum_weights += m_out * k_in
            sum_bits += recomp_bits
            layer_shapes.append((m_out, k_in))

            for sha_k in ("codes_sha256", "scales_sha256", "dequant_f16_sha256"):
                val = prec.get(sha_k)
                v_require(
                    type(val) is str and len(val) == 64 and all(c in "0123456789abcdef" for c in val),
                    "ERR_PROJ_TENSOR_SHA",
                    f"Missing or invalid {sha_k} on {pname}",
                )

            # Verify embedded base64 payloads when present (local/small bundles)
            if "codes_b64" in prec:
                raw_codes = base64.b64decode(prec["codes_b64"].encode("ascii"), validate=True)
                v_require(len(raw_codes) == m_out * k_in, "ERR_CODES_B64_LEN", f"codes_b64 length mismatch on {pname}")
                v_require(sha256_hex(raw_codes) == prec["codes_sha256"], "ERR_CODES_B64_SHA", f"codes_b64 SHA mismatch on {pname}")
            if "scales_f16_b64" in prec:
                raw_scales = base64.b64decode(prec["scales_f16_b64"].encode("ascii"), validate=True)
                v_require(len(raw_scales) == m_out * 2, "ERR_SCALES_B64_LEN", f"scales_f16_b64 length mismatch on {pname}")
                v_require(sha256_hex(raw_scales) == prec["scales_sha256"], "ERR_SCALES_B64_SHA", f"scales_f16_b64 SHA mismatch on {pname}")

            rolling_entries.append({
                "layer_index": l_rec["layer_index"],
                "proj": pname,
                "shape": [m_out, k_in],
                "codes_sha256": prec["codes_sha256"],
                "scales_sha256": prec["scales_sha256"],
                "dequant_f16_sha256": prec["dequant_f16_sha256"],
            })

    v_require(sum_weights == cert_doc["total_weights"], "ERR_TOTAL_WEIGHTS_SUM", "Sum of layer weights != total_weights")
    v_require(sum_bits == cert_doc["total_compiled_bits"], "ERR_TOTAL_BITS_SUM", "Sum of layer bits != total_compiled_bits")
    expected_cap = exact_target_bit_budget(layer_shapes, target_bits=target_bits, max_scale_bits=16)
    v_require(
        cert_doc["expected_bit_budget"] == expected_cap,
        "ERR_BIT_BUDGET_MISMATCH",
        f"certificate expected_bit_budget {cert_doc['expected_bit_budget']} != preregistered cap {expected_cap}",
    )
    recomp_bpw = format_q(exact_effective_bpw(sum_bits, sum_weights))
    v_require(recomp_bpw == cert_doc["effective_bpw_q"], "ERR_BPW_MISMATCH", "effective_bpw_q disagrees with exact rational")

    recomp_all_tensors_sha = sha256_hex(canonical_json_bytes(rolling_entries))
    v_require(
        weights_doc.get("all_tensors_sha256") == recomp_all_tensors_sha,
        "ERR_ALL_TENSORS_SHA_MISMATCH",
        "weights_pack.all_tensors_sha256 disagrees with full per-layer tensor digest roll-up",
    )


def verify_bundle(
    bundle_dir: str,
    *,
    live_lean: bool = True,
    require_accepted: bool = False,
    audit_pkg_ast: bool = True,
) -> dict[str, Any]:
    """Fail-closed end-to-end verification of a compiled pcwsc bundle directory."""
    bdir = Path(bundle_dir)
    # Enforce full ancestor O_DIRECTORY|O_NOFOLLOW walk on bundle_dir itself!
    bdir_fd = _open_dir_nofollow(bdir)
    os.close(bdir_fd)

    # 1. Optional AST audit of pcwsc pure-Q core modules
    ast_audit: dict[str, Any] = {}
    if audit_pkg_ast:
        pkg_dir = Path(__file__).resolve().parent
        ast_audit["oracle"] = audit_pure_q_ast(pkg_dir / "oracle.py", profile="oracle")
        ast_audit["cert_emitter"] = audit_pure_q_ast(pkg_dir / "cert_emitter.py", profile="emitter")

    # 2. Strict exact-Q JSON loading of certificate.json and weights_pack.json
    cert_path = bdir / "certificate.json"
    weights_path = bdir / "weights_pack.json"
    cert_doc = load_strict_json_file(cert_path, exact_q=True)
    weights_doc = load_strict_json_file(weights_path, exact_q=True)

    # 3. Closed top-level keyset & payload_sha256 verification
    v_require(set(cert_doc.keys()) == ALLOWED_CERT_TOP_KEYS, "CERT_KEYSET_MISMATCH", "Unexpected or missing certificate keys")
    claimed_payload_sha = cert_doc["payload_sha256"]
    v_require(type(claimed_payload_sha) is str and len(claimed_payload_sha) == 64, "ERR_PAYLOAD_SHA_MISMATCH", "Bad payload_sha256 format")
    doc_no_payload = {k: v for k, v in cert_doc.items() if k != "payload_sha256"}
    recomputed_payload_sha = sha256_hex(canonical_json_bytes(doc_no_payload))
    v_require(
        recomputed_payload_sha == claimed_payload_sha,
        "ERR_PAYLOAD_SHA_MISMATCH",
        f"payload_sha256 mismatch: expected {claimed_payload_sha}, computed {recomputed_payload_sha}",
    )

    # 4. Weights pack SHA-256 & full metadata/tensor cross-check verification
    recomputed_weights_sha = sha256_hex(_read_regular_file_bytes(weights_path))
    v_require(
        recomputed_weights_sha == cert_doc["weights_sha256"],
        "ERR_WEIGHTS_SHA_MISMATCH",
        "weights_pack.json SHA-256 mismatch",
    )
    _verify_weights_pack_cross_checks(weights_doc, cert_doc)

    # 5. Strictly cal-only closed keyset & zero X_eval peeking scan
    ap = cert_doc["apriori_cal_cert"]
    v_require(type(ap) is dict, "APRIORI_NOT_DICT", "apriori_cal_cert must be dict")
    _scan_no_eval_peeking(ap)
    v_require(set(ap.keys()) == ALLOWED_APRIORI_CERT_KEYS, "APRIORI_KEYSET_MISMATCH", "Unexpected keys in apriori_cal_cert")
    v_require(
        ap["certificate_mode"] == "apriori_cal_only_zero_eval_access",
        "ERR_CERT_MODE",
        f"Invalid certificate_mode: {ap['certificate_mode']!r}",
    )

    # 6. cert_core_sha256 verification
    cert_core = {k: cert_doc[k] for k in CERT_CORE_KEYS}
    recomputed_core_sha = sha256_hex(canonical_json_bytes(cert_core))
    v_require(
        recomputed_core_sha == cert_doc["cert_core_sha256"],
        "ERR_CORE_SHA_MISMATCH",
        "cert_core_sha256 mismatch",
    )

    # 7. Independent exact-Q re-evaluation of every certificate field
    re_eval = q_evaluate_apriori_certificate(
        mode=cert_doc["mode"],
        n_cal=ap["n_cal"],
        k_max=ap["k_max"],
        shrinkage_scaled=ap["shrinkage_scaled"],
        lambdas_s=ap["lambdas_scaled"],
        eps_s=ap["epsilons_scaled"],
        cal_rms_s=ap["cal_rms_scaled"],
        apriori_budget_s=ap["apriori_budget_rms_scaled"],
        cone_bound_s=ap["cone_bound_scaled"],
        cone_budget_s=ap["cone_budget_scaled"],
        total_compiled_bits=cert_doc["total_compiled_bits"],
        expected_bit_budget=cert_doc["expected_bit_budget"],
        scale_d=ap["scale_denom"],
    )
    v_require(ap["scale_denom"] == SCALE_DENOM, "BAD_SCALE", "Unexpected scale_denom")
    for field in (
        "computed_bounds_scaled",
        "final_bound_scaled",
        "wishart_lhs",
        "wishart_threshold",
        "wishart_ok",
        "cal_all_layers_le",
        "budget_ok",
        "cone_ok",
        "bits_ok",
        "overfit_obstruction",
        "apriori_accepted",
        "exact_final_bound_q",
    ):
        v_require(
            strict_json_eq(ap[field], re_eval[field]),
            "ERR_EXACT_Q_MISMATCH",
            f"Field {field!r} disagrees with exact-Q recomputation",
        )

    # 8. Deterministic Lean source re-emission parity & SHA-256 check
    lean_rel = cert_doc["lean_cert_file"]
    v_require(lean_rel == f"{LEAN_NAMESPACE}.lean", "BAD_LEAN_FILENAME", f"Unexpected lean_cert_file {lean_rel!r}")
    v_require(cert_doc["lean_toolchain"] == LEAN_TOOLCHAIN, "BAD_LEAN_TOOLCHAIN", "Unexpected lean_toolchain")
    lean_path = bdir / lean_rel
    disk_lean_bytes = _read_regular_file_bytes(lean_path)
    disk_lean_sha = sha256_hex(disk_lean_bytes)
    v_require(
        disk_lean_sha == cert_doc["lean_cert_sha256"],
        "ERR_LEAN_CERT_TAMPERED",
        "CompiledModelCert.lean SHA-256 mismatch",
    )

    expected_src, expected_meta = render_lean_cert_source(cert_core, recomputed_core_sha)
    v_require(
        disk_lean_bytes == expected_src.encode("utf-8"),
        "ERR_LEAN_REEMIT_MISMATCH",
        "CompiledModelCert.lean bytes differ from deterministic re-emission",
    )
    v_require(
        strict_json_eq(cert_doc["lean_theorem_names"], expected_meta["theorem_names"])
        and cert_doc["lean_theorem_count"] == expected_meta["theorem_count"] == EXPECTED_CERT_THEOREM_COUNT,
        "ERR_LEAN_THM_META_MISMATCH",
        "Lean theorem metadata mismatch",
    )

    # 9. Standalone Lake project validation (lakefile.toml whitelist, 0 packages, exact hashes)
    lake_audit = audit_standalone_lake_project(
        bdir,
        expected_theorems=expected_meta["theorem_names"],
        expected_lake_hashes=cert_doc["lake_project_sha256"],
    )

    # 10. Static Lean 4.36.0 audit
    static_lean = audit_lean_cert_static(lean_path, expected_theorems=expected_meta["theorem_names"])

    # 11. Live Lean 4.36.0 kernel + leanchecker --fresh verification (default ON)
    live_lean_res: dict[str, Any] | None = None
    if live_lean:
        live_lean_res = verify_lean_cert_live(
            str(lean_path),
            expected_theorems=expected_meta["theorem_names"],
            bundle_lake_dir=str(bdir),
        )

    # 12. Optional --require-accepted gate (rejects overfit/unaccepted bundles fail-closed)
    if require_accepted and not re_eval["apriori_accepted"]:
        raise VerificationError(
            f"[ERR_APRIORI_CERT_REJECTED] Bundle certificate is cryptographically valid but rejected a priori "
            f"(overfit_obstruction={re_eval['overfit_obstruction']}, wishart_ok={re_eval['wishart_ok']}, "
            f"budget_ok={re_eval['budget_ok']}, cone_ok={re_eval['cone_ok']}, bits_ok={re_eval['bits_ok']}, "
            f"cal_all_layers_le={re_eval['cal_all_layers_le']})"
        )

    verdict: dict[str, Any] = {
        "schema": "pcwsc_verify_verdict.v2",
        "bundle_dir": str(bdir),
        "model_id": cert_doc["model_id"],
        "mode": cert_doc["mode"],
        "bits": cert_doc["bits"],
        "verification_mode": "live_lean_verified" if live_lean else "static_only",
        "integrity_passed": True,
        "live_lean_verified": bool(live_lean and live_lean_res is not None),
        "apriori_accepted": re_eval["apriori_accepted"],
        "overfit_obstruction": re_eval["overfit_obstruction"],
        "wishart_ok": re_eval["wishart_ok"],
        "cal_all_layers_le": re_eval["cal_all_layers_le"],
        "budget_ok": re_eval["budget_ok"],
        "cone_ok": re_eval["cone_ok"],
        "bits_ok": re_eval["bits_ok"],
        "payload_sha256": recomputed_payload_sha,
        "lean_cert_sha256": disk_lean_sha,
        "lake_project": lake_audit,
        "ast_audit": ast_audit,
        "static_lean": static_lean,
    }
    if live_lean_res is not None:
        verdict["live_lean"] = live_lean_res
    return verdict
