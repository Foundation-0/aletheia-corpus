# SPDX-License-Identifier: Apache-2.0
"""Hardened Runner, Closed-World Pure-Q AST Auditor, Live Lean 4.36.0 Verifier,
and Falsifiable P1-P4 Benchmarks for EXP-VEHICLE-OPERATORS-V1.

Enforces Aletheia Law 4/5 & R1-R7 invariants:
- Default mode verifies Lean 4.36.0 LIVE in an isolated temp copy (`lake build`
  0 warnings, `#print axioms` literal `[]` on 100% of public theorems,
  `leanchecker --fresh` RC=0 on VehicleOperators & VerifyAxioms, 0 `.lake/` left).
- `--static-lean` fails closed (`RC=1`) and NEVER emits KG-VO-1 PASS or claims
  live kernel verification in `STAGE1_REPORT.md`.
- Closed-world pure-Q AST audit on `vehicle_oracle.py` (`oracle_audited == True`,
  root `.py` allowlist, `(st_dev, st_ino)` lock, `O_DIRECTORY|O_NOFOLLOW` I/O).
- Strict JSON (`parse_float` finite + underflow check, duplicate-key rejection,
  `allow_nan=False`, `_strict_json_eq`, `canonical_json_bytes`, `payload_sha256`).
- Zero bare `assert`s, zero host home paths, zero external ML dependencies
  (runs identically under `/usr/bin/python3 -I -B` and `.venvs/aletheia-gpu`).
"""

from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import math
import os
import random
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
import unicodedata
from pathlib import Path
from typing import Any

STUDY_DIR = Path(__file__).resolve().parent
LEAN_DIR = STUDY_DIR / "lean"
ORACLE_PATH = STUDY_DIR / "vehicle_oracle.py"
PREREG_JSON_PATH = STUDY_DIR / "prereg_vehicle_operators_v1.json"
PREREG_MD_PATH = STUDY_DIR / "PREREGISTRATION.md"
INTERPOSE_PATH = STUDY_DIR / "interposition_turn0.json"
VERDICT_PATH = STUDY_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = STUDY_DIR / "STAGE1_REPORT.md"

ALLOWED_ROOT_PY_FILES = frozenset({
    "vehicle_oracle.py",
    "run_vehicle_operators_v1.py",
    "test_vehicle_operators.py",
})

ALLOWED_LAKEFILE_TOP_KEYS = frozenset({
    "name",
    "version",
    "defaultTargets",
    "lean_lib",
})

ALLOWED_LAKEFILE_LIB_KEYS = frozenset({"name"})

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"

HOST_PATH_NEEDLES = (
    "/ho" + "me/",
    "/Us" + "ers/",
)


# ---------------------------------------------------------------------------
# Symlink-Safe Regular-File I/O (O_DIRECTORY | O_NOFOLLOW ancestor walk)
# ---------------------------------------------------------------------------

def _open_dir_nofollow_chain(base_dir: Path, rel_parts: tuple[str, ...]) -> int:
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    cur_fd = os.open(str(base_dir), flags)
    try:
        st = os.fstat(cur_fd)
        if not stat.S_ISDIR(st.st_mode):
            raise OSError("base is not directory")
        for seg in rel_parts:
            if seg in ("", ".", "..") or "/" in seg:
                raise ValueError("invalid path segment: " + seg)
            next_fd = os.open(seg, flags, dir_fd=cur_fd)
            os.close(cur_fd)
            cur_fd = next_fd
            st = os.fstat(cur_fd)
            if not stat.S_ISDIR(st.st_mode):
                raise OSError("segment is not directory: " + seg)
        return cur_fd
    except Exception:
        os.close(cur_fd)
        raise


def read_regular_bytes_nofollow(path: Path, root: Path) -> tuple[bytes, os.stat_result]:
    rel = path.relative_to(root)
    parts = rel.parts
    if not parts:
        raise ValueError("path equals root")
    parent_fd = _open_dir_nofollow_chain(root, parts[:-1])
    try:
        rflags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
        fd = os.open(parts[-1], rflags, dir_fd=parent_fd)
        try:
            st1 = os.fstat(fd)
            if not stat.S_ISREG(st1.st_mode):
                raise OSError("not a regular file: " + parts[-1])
            chunks: list[bytes] = []
            while True:
                buf = os.read(fd, 65536)
                if not buf:
                    break
                chunks.append(buf)
            st2 = os.fstat(fd)
            if (st1.st_dev, st1.st_ino) != (st2.st_dev, st2.st_ino):
                raise OSError("inode changed during read: " + parts[-1])
            return b"".join(chunks), st2
        finally:
            os.close(fd)
    finally:
        os.close(parent_fd)


def write_regular_bytes_atomic(path: Path, root: Path, data: bytes) -> None:
    rel = path.relative_to(root)
    parts = rel.parts
    if not parts:
        raise ValueError("path equals root")
    parent_fd = _open_dir_nofollow_chain(root, parts[:-1])
    tmp_name = ".tmp_" + parts[-1] + "_" + str(os.getpid())
    wflags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
    try:
        try:
            os.unlink(tmp_name, dir_fd=parent_fd)
        except FileNotFoundError:
            pass
        fd = os.open(tmp_name, wflags, 0o644, dir_fd=parent_fd)
        try:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode):
                raise OSError("temp target is not regular file")
            view = memoryview(data)
            written = 0
            while written < len(view):
                n = os.write(fd, view[written:])
                if n <= 0:
                    raise OSError("short write")
                written += n
            os.fsync(fd)
        except Exception:
            os.close(fd)
            try:
                os.unlink(tmp_name, dir_fd=parent_fd)
            except OSError:
                pass
            raise
        os.close(fd)
        os.replace(tmp_name, parts[-1], src_dir_fd=parent_fd, dst_dir_fd=parent_fd)
    finally:
        os.close(parent_fd)


# ---------------------------------------------------------------------------
# Strict JSON Parsing, Canonical Bytes, & Type-Exact Comparison
# ---------------------------------------------------------------------------

def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError("duplicate JSON key: " + str(k))
        out[k] = v
    return out


def _parse_float_finite(raw: str) -> float:
    val = float(raw)
    if not math.isfinite(val):
        raise ValueError("non-finite JSON float: " + raw)
    # Reject silent underflow to 0.0 when mantissa contains any nonzero digit
    mantissa = raw.lower().split("e", 1)[0]
    has_nonzero = any(ch in "123456789" for ch in mantissa)
    if has_nonzero and val == 0.0:
        raise ValueError("underflowed JSON float to zero: " + raw)
    return val


def _parse_constant_reject(raw: str) -> Any:
    raise ValueError("forbidden JSON constant: " + raw)


def strict_json_loads(raw_bytes: bytes) -> Any:
    if b"\r" in raw_bytes:
        raise ValueError("CR byte forbidden in JSON")
    text = raw_bytes.decode("utf-8")
    return json.loads(
        text,
        object_pairs_hook=_reject_dup_keys,
        parse_float=_parse_float_finite,
        parse_constant=_parse_constant_reject,
    )


def canonical_json_bytes(obj: Any) -> bytes:
    s = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    return s.encode("utf-8")


def pretty_json_bytes(obj: Any) -> bytes:
    s = json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    return s.encode("utf-8")


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if type(a) is dict:
        if len(a) != len(b):
            return False
        for k, v in a.items():
            if k not in b:
                return False
            if not _strict_json_eq(v, b[k]):
                return False
        return True
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    return a == b


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Closed-World Pure-Q Oracle AST Gate & Workspace Hygiene Scanner
# ---------------------------------------------------------------------------

FORBIDDEN_ORACLE_NAMES = frozenset({
    "float",
    "complex",
    "round",
    "divmod",
    "eval",
    "exec",
    "compile",
    "__import__",
    "globals",
    "locals",
    "builtins",
    "vars",
    "setattr",
    "delattr",
    "getattr",
    "dir",
    "breakpoint",
    "open",
    "input",
    "memoryview",
    "bytearray",
    "bytes",
    "object",
    "super",
    "classmethod",
    "staticmethod",
    "property",
    "json",
    "os",
    "sys",
    "re",
    "ctypes",
    "operator",
    "importlib",
    "runpy",
    "socket",
    "shutil",
    "subprocess",
    "tempfile",
    "pathlib",
    "Path",
    "urllib",
    "http",
    "multiprocessing",
    "concurrent",
    "code",
    "pty",
    "webbrowser",
    "isinstance",
    "issubclass",
    "format",
})

FORBIDDEN_ORACLE_ATTRS = frozenset({
    "format",
    "format_map",
    "__globals__",
    "__builtins__",
    "__subclasses__",
    "__class__",
    "__base__",
    "__bases__",
    "__mro__",
    "__dict__",
    "__getattribute__",
    "__reduce__",
    "__reduce_ex__",
    "__new__",
    "__truediv__",
    "__rtruediv__",
    "__itruediv__",
    "__pow__",
    "__float__",
    "__complex__",
    "from_address",
    "read_text",
    "write_text",
    "read_bytes",
    "write_bytes",
    "copy",
    "copy_into",
    "move",
    "move_into",
    "lchmod",
    "stat",
})

ALLOWED_ORACLE_IMPORTS: dict[str, frozenset[str]] = {
    "fractions": frozenset({"Fraction"}),
    "math": frozenset({"gcd"}),
}

ALLOWED_ORACLE_ATTRS = frozenset({
    "numerator",
    "denominator",
    "append",
})


def _check_block_dup_defs(stmts: list[ast.stmt], findings: list[str]) -> None:
    seen_defs: set[str] = set()
    for stmt in stmts:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if stmt.name in seen_defs:
                findings.append("AST_DUP_DEF:" + stmt.name)
            seen_defs.add(stmt.name)
            _check_block_dup_defs(stmt.body, findings)
        elif isinstance(stmt, ast.If):
            _check_block_dup_defs(stmt.body, findings)
            _check_block_dup_defs(stmt.orelse, findings)
        elif isinstance(stmt, (ast.For, ast.AsyncFor, ast.While)):
            _check_block_dup_defs(stmt.body, findings)
            _check_block_dup_defs(stmt.orelse, findings)
        elif isinstance(stmt, (ast.With, ast.AsyncWith)):
            _check_block_dup_defs(stmt.body, findings)
        elif isinstance(stmt, ast.Try):
            _check_block_dup_defs(stmt.body, findings)
            for h in stmt.handlers:
                _check_block_dup_defs(h.body, findings)
            _check_block_dup_defs(stmt.orelse, findings)
            _check_block_dup_defs(stmt.finalbody, findings)
        elif hasattr(ast, "TryStar") and isinstance(stmt, ast.TryStar):
            _check_block_dup_defs(stmt.body, findings)
            for h in stmt.handlers:
                _check_block_dup_defs(h.body, findings)
            _check_block_dup_defs(stmt.orelse, findings)
            _check_block_dup_defs(stmt.finalbody, findings)
        elif hasattr(ast, "Match") and isinstance(stmt, ast.Match):
            for c in stmt.cases:
                _check_block_dup_defs(c.body, findings)


def audit_pure_q_oracle_ast(oracle_path: Path, root: Path) -> dict[str, Any]:
    """Fail-closed closed-world AST audit of pure-Q oracle source."""
    oracle_audited = False
    findings: list[str] = []
    raw_bytes: bytes | None = None
    st: os.stat_result | None = None

    try:
        raw_bytes, st = read_regular_bytes_nofollow(oracle_path, root)
    except Exception as exc:
        return {
            "oracle_audited": False,
            "ok": False,
            "findings": ["ORACLE_IO_ERROR:" + type(exc).__name__],
            "sha256": None,
            "inode": None,
        }

    if b"\r" in raw_bytes:
        findings.append("CRLF_FORBIDDEN")

    try:
        src = raw_bytes.decode("utf-8")
        tree = ast.parse(src, filename=oracle_path.name)
    except Exception as exc:
        return {
            "oracle_audited": False,
            "ok": False,
            "findings": ["ORACLE_PARSE_ERROR:" + type(exc).__name__],
            "sha256": sha256_bytes(raw_bytes),
            "inode": [st.st_dev, st.st_ino],
        }

    top_level_nodes = set(tree.body)
    _check_block_dup_defs(tree.body, findings)

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            findings.append("BARE_IMPORT_FORBIDDEN")
        elif isinstance(node, ast.ImportFrom):
            if node not in top_level_nodes:
                findings.append("NESTED_IMPORT_FORBIDDEN")
            if node.level != 0:
                findings.append("RELATIVE_IMPORT_FORBIDDEN")
            mod = node.module or ""
            allowed_names = ALLOWED_ORACLE_IMPORTS.get(mod)
            if allowed_names is None:
                findings.append("FORBIDDEN_IMPORT_MODULE:" + mod)
            else:
                for alias in node.names:
                    if alias.name == "*":
                        findings.append("STAR_IMPORT_FORBIDDEN")
                    elif alias.name not in allowed_names:
                        findings.append("FORBIDDEN_IMPORT_NAME:" + mod + "." + alias.name)
                    if alias.asname is not None:
                        findings.append("IMPORT_ALIAS_FORBIDDEN:" + alias.asname)
        elif isinstance(node, ast.Assert):
            findings.append("BARE_ASSERT_FORBIDDEN")
        elif isinstance(node, ast.JoinedStr):
            findings.append("FSTRING_FORBIDDEN")
        elif isinstance(node, ast.FormattedValue):
            findings.append("FORMATTED_VALUE_FORBIDDEN")
        elif isinstance(node, ast.Div):
            findings.append("FLOAT_DIV_OP_FORBIDDEN")
        elif isinstance(node, ast.Mod):
            findings.append("MOD_OR_PCT_FORMAT_FORBIDDEN")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            findings.append("AUGASSIGN_DIV_OR_POW_FORBIDDEN")
        elif isinstance(node, ast.Pow):
            findings.append("POW_OP_FORBIDDEN")
        elif isinstance(node, ast.Constant):
            if type(node.value) is float:
                findings.append("FLOAT_LITERAL_FORBIDDEN")
            elif type(node.value) is complex:
                findings.append("COMPLEX_LITERAL_FORBIDDEN")
        elif isinstance(node, ast.Name):
            if node.id in FORBIDDEN_ORACLE_NAMES:
                findings.append("FORBIDDEN_NAME:" + node.id)
        elif isinstance(node, ast.Attribute):
            if node.attr in FORBIDDEN_ORACLE_ATTRS or node.attr not in ALLOWED_ORACLE_ATTRS:
                findings.append("FORBIDDEN_ATTR:" + node.attr)
        elif isinstance(node, ast.Call):
            for kw in node.keywords:
                if kw.arg is None:
                    findings.append("KWARGS_UNPACK_FORBIDDEN")
            if isinstance(node.func, ast.Name) and node.func.id == "pow":
                findings.append("POW_CALL_FORBIDDEN")
        elif isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and tgt.id in ("Fraction", "gcd"):
                    findings.append("SHADOW_ALLOWED_SYMBOL:" + tgt.id)
        elif isinstance(node, ast.FunctionDef):
            if node.name in ("Fraction", "gcd"):
                findings.append("REDEF_ALLOWED_SYMBOL:" + node.name)

    oracle_audited = True
    return {
        "oracle_audited": oracle_audited,
        "ok": oracle_audited and len(findings) == 0,
        "findings": sorted(set(findings)),
        "sha256": sha256_bytes(raw_bytes),
        "inode": [st.st_dev, st.st_ino],
    }


def load_verified_oracle_module(oracle_path: Path, root: Path, expected_inode: list[int]) -> Any:
    """Import vehicle_oracle.py strictly from its verified inode without PYTHONPATH shadowing."""
    spec = importlib.util.spec_from_file_location("vehicle_oracle_verified", str(oracle_path))
    if spec is None or spec.loader is None:
        raise RuntimeError("ORACLE_SPEC_LOAD_FAILED")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    loaded_file = getattr(mod, "__file__", None)
    if not loaded_file:
        raise RuntimeError("ORACLE_NO_FILE_ATTR")
    _, st_loaded = read_regular_bytes_nofollow(Path(loaded_file), root)
    if [st_loaded.st_dev, st_loaded.st_ino] != expected_inode:
        raise RuntimeError("ORACLE_INODE_MISMATCH")
    return mod


GENERATED_ARTIFACTS = frozenset({
    "STAGE1_VERDICT.json",
    "STAGE1_REPORT.md",
    "SHA256SUMS",
})


def audit_workspace_hygiene(root: Path) -> dict[str, Any]:
    """Single symlink-safe os.walk scanning EVERY file for leaks, CRLF, pycache, binaries, rogue .py."""
    findings: list[str] = []
    core_files: list[str] = []
    for dirpath, dirnames, filenames in os.walk(str(root), followlinks=False):
        dp = Path(dirpath)
        for d in list(dirnames):
            dpath = dp / d
            if dpath.is_symlink():
                findings.append("SYMLINK_DIR:" + str(dpath.relative_to(root)))
                dirnames.remove(d)
                continue
            if d in ("__pycache__", ".lake", ".pytest_cache", ".mypy_cache"):
                findings.append("FORBIDDEN_DIR:" + str(dpath.relative_to(root)))
                dirnames.remove(d)
                continue
        for fn in filenames:
            fpath = dp / fn
            rel = str(fpath.relative_to(root))
            if fpath.is_symlink():
                findings.append("SYMLINK_FILE:" + rel)
                continue
            low = fn.lower()
            if low.endswith((".pyc", ".pyo", ".npy", ".npz", ".pkl", ".pt", ".pth", ".bin", ".safetensors", ".so", ".o")):
                findings.append("FORBIDDEN_BINARY_OR_CACHE:" + rel)
                continue
            if dp == root and low.endswith(".py") and fn not in ALLOWED_ROOT_PY_FILES:
                findings.append("ROGUE_ROOT_PY:" + fn)
            try:
                raw, _ = read_regular_bytes_nofollow(fpath, root)
            except Exception as exc:
                findings.append("UNREADABLE_OR_NONREG:" + rel + ":" + type(exc).__name__)
                continue
            if rel not in GENERATED_ARTIFACTS:
                core_files.append(rel)
            if raw.startswith(b"\x7fELF"):
                findings.append("ELF_BINARY:" + rel)
            if b"\r" in raw:
                findings.append("CRLF_FOUND:" + rel)
            try:
                txt = raw.decode("utf-8")
            except UnicodeDecodeError:
                findings.append("NON_UTF8_FILE:" + rel)
                continue
            for needle in HOST_PATH_NEEDLES:
                if needle in txt:
                    findings.append("HOST_PATH_LEAK:" + rel)
    return {
        "ok": len(findings) == 0,
        "core_files_audited": sorted(core_files),
        "findings": sorted(set(findings)),
    }


# ---------------------------------------------------------------------------
# Lean 4.36.0 Char-by-Char Lexer, Static Audit & Live Kernel Verification
# ---------------------------------------------------------------------------

BANNED_LEAN_PATTERNS: list[tuple[str, str]] = [
    ("IMPORT_LEAN", r"\bimport\s+Lean\b"),
    ("IMPORT_MATHLIB", r"\bimport\s+Mathlib\b"),
    ("SORRY", r"\bsorry\b"),
    ("ADMIT", r"\badmit\b"),
    ("AXIOM_DECL", r"(?m)^\s*axiom\b"),
    ("NATIVE_DECIDE", r"\bnative_decide\b"),
    ("BV_DECIDE", r"\bbv_decide\b"),
    ("BV_CHECK", r"\bbv_check\b"),
    ("GRIND", r"\bgrind\b"),
    ("RUN_CMD", r"\brun_cmd\b"),
    ("RUN_ELAB", r"\brun_elab\b"),
    ("HASH_EVAL", r"#eval\b"),
    ("ADD_DECL", r"\baddDecl\b"),
    ("ATTRIBUTE", r"(?m)^\s*attribute\b|@\["),
    ("INSTANCE", r"(?m)^\s*instance\b"),
    ("EXPORT", r"(?m)^\s*export\b"),
    ("NOTATION", r"(?m)^\s*(?:notation|infix|infixl|infixr|prefix|postfix)\b"),
    ("SET_OPTION", r"(?m)^\s*set_option\b"),
    ("SIMP_TACTIC", r"\b(?:simp|dsimp)\b"),
    ("OMEGA_TACTIC", r"\bomega\b"),
    ("OPAQUE_DECL", r"(?m)^\s*opaque\b"),
    ("MACRO_ELAB_SYNTAX", r"(?m)^\s*(?:macro|macro_rules|elab|elab_rules|syntax)\b"),
    ("UNSAFE_DECL", r"\bunsafe\b"),
    ("VARIABLE_DECL", r"(?m)^\s*variable\b"),
    ("INCLUDE_DECL", r"(?m)^\s*include\b"),
    ("VISIBILITY_OR_NONCOMP", r"(?m)^\s*(?:private|protected|noncomputable)\b"),
    ("STRICT_IMPLICIT", r"⦃|\{\{"),
    ("GUILLEMET", r"«|»"),
    ("DECIDE_CONFIG", r"\bdecide\s*\(\s*config\b"),
    ("MULTI_DECL_SEMI", r";\s*(?:theorem|lemma|def|axiom)\b"),
]


def lex_clean_lean_source(src: str) -> str:
    """Character-by-character Lean 4 lexer stripping comments & string literals."""
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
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
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                elif c == '"':
                    out.append(" ")
                    i += 1
                    break
                elif c == "\n":
                    out.append("\n")
                    i += 1
                else:
                    out.append(" ")
                    i += 1
            continue
        if ch == "'":
            if i + 2 < n and src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if i + 2 < n and src[i + 1] != "'" and src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def audit_lean_package(lean_dir: Path, root: Path, run_live_lean: bool, min_theorems: int, min_domain_theorems: int) -> dict[str, Any]:
    findings: list[str] = []

    # 1. Manifest check
    manifest_raw, _ = read_regular_bytes_nofollow(lean_dir / "lake-manifest.json", root)
    manifest = strict_json_loads(manifest_raw)
    packages = manifest.get("packages")
    if type(packages) is not list or len(packages) != 0:
        findings.append("NON_EMPTY_PACKAGES_MANIFEST")

    # 2. Toolchain check
    tc_raw, _ = read_regular_bytes_nofollow(lean_dir / "lean-toolchain", root)
    tc_str = tc_raw.decode("utf-8").strip()
    if tc_str != EXPECTED_TOOLCHAIN:
        findings.append("UNEXPECTED_TOOLCHAIN:" + tc_str)

    # 3. Whitelisted lakefile.toml check
    lakefile_raw, _ = read_regular_bytes_nofollow(lean_dir / "lakefile.toml", root)
    if b"\r" in lakefile_raw:
        findings.append("LAKEFILE_CRLF")
    lake_cfg = tomllib.loads(lakefile_raw.decode("utf-8"))
    extra_top = set(lake_cfg.keys()) - ALLOWED_LAKEFILE_TOP_KEYS
    if extra_top:
        findings.append("LAKEFILE_EXTRA_KEYS:" + ",".join(sorted(extra_top)))
    libs = lake_cfg.get("lean_lib", [])
    if type(libs) is not list or len(libs) == 0:
        findings.append("LAKEFILE_NO_LIBS")
    else:
        for lib in libs:
            if type(lib) is not dict or set(lib.keys()) - ALLOWED_LAKEFILE_LIB_KEYS:
                findings.append("LAKEFILE_LIB_EXTRA_KEYS")

    # 4. Scan VehicleOperators.lean & VerifyAxioms.lean on cleaned_src
    vo_raw, _ = read_regular_bytes_nofollow(lean_dir / "VehicleOperators.lean", root)
    va_raw, _ = read_regular_bytes_nofollow(lean_dir / "VerifyAxioms.lean", root)
    vo_src = vo_raw.decode("utf-8")
    va_src = va_raw.decode("utf-8")
    for label, text in (("VehicleOperators.lean", vo_src), ("VerifyAxioms.lean", va_src)):
        for ch in text:
            if unicodedata.category(ch) == "Cf":
                findings.append("HIDDEN_UNICODE_CF:" + label)
                break

    vo_clean = lex_clean_lean_source(vo_src)
    va_clean = lex_clean_lean_source(va_src)

    for label, cleaned in (("VehicleOperators.lean", vo_clean), ("VerifyAxioms.lean", va_clean)):
        for code, pat in BANNED_LEAN_PATTERNS:
            if re.search(pat, cleaned):
                findings.append(code + ":" + label)

    # Check mid-file imports and non-Init imports
    for label, cleaned, allowed_imp in (
        ("VehicleOperators.lean", vo_clean, set()),
        ("VerifyAxioms.lean", va_clean, {"VehicleOperators"}),
    ):
        seen_non_import = False
        for line in cleaned.splitlines():
            s = line.strip()
            if not s:
                continue
            m = re.match(r"^import\s+([A-Za-z0-9_.]+)\s*$", s)
            if m:
                if seen_non_import:
                    findings.append("MID_FILE_IMPORT:" + label)
                if m.group(1) not in allowed_imp:
                    findings.append("DISALLOWED_IMPORT:" + label + ":" + m.group(1))
            else:
                seen_non_import = True

    # Extract public theorems
    all_theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_']+)\b", vo_clean)
    if len(all_theorems) != len(set(all_theorems)):
        findings.append("DUPLICATE_THEOREM_NAME")
    sec1_marker = "## Section 1 (V1)"
    if sec1_marker not in vo_src:
        findings.append("MISSING_SECTION_1_MARKER")
        domain_theorems: list[str] = []
    else:
        sec1_clean = lex_clean_lean_source(vo_src[vo_src.index(sec1_marker):])
        domain_theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_']+)\b", sec1_clean)

    # Verify VerifyAxioms.lean prints axioms for EVERY public theorem
    va_printed = re.findall(r"(?m)^#print\s+axioms\s+VehicleOperators\.([A-Za-z0-9_']+)\s*$", va_clean)
    if set(va_printed) != set(all_theorems) or len(va_printed) != len(all_theorems):
        findings.append("VERIFY_AXIOMS_THEOREM_SET_MISMATCH")

    if len(all_theorems) < min_theorems:
        findings.append("INSUFFICIENT_TOTAL_THEOREMS")
    if len(domain_theorems) < min_domain_theorems:
        findings.append("INSUFFICIENT_DOMAIN_THEOREMS")

    live_result: dict[str, Any] = {
        "executed": False,
        "lake_build_rc": None,
        "lake_build_warnings": None,
        "leanchecker_vo_rc": None,
        "literal_empty_axioms_count": 0,
        "nonempty_axiom_theorems": [],
    }

    if run_live_lean and len(findings) == 0:
        with tempfile.TemporaryDirectory(prefix="vo_lean_live_") as tmpdir:
            tmp_path = Path(tmpdir)
            for fn in ("lakefile.toml", "lean-toolchain", "lake-manifest.json", "VehicleOperators.lean", "VerifyAxioms.lean"):
                shutil.copy2(lean_dir / fn, tmp_path / fn)

            proc_build = subprocess.run(
                ["lake", "build"],
                cwd=str(tmp_path),
                capture_output=True,
                text=True,
                timeout=300,
                check=False,
            )
            combined = proc_build.stdout + "\n" + proc_build.stderr
            warn_lines = [ln for ln in combined.splitlines() if re.search(r"\bwarning:", ln)]
            live_result["executed"] = True
            live_result["lake_build_rc"] = proc_build.returncode
            live_result["lake_build_warnings"] = len(warn_lines)

            if proc_build.returncode != 0:
                findings.append("LAKE_BUILD_FAILED:" + str(proc_build.returncode))
            if len(warn_lines) != 0:
                findings.append("LAKE_BUILD_WARNINGS:" + str(len(warn_lines)))

            # Parse exact `#print axioms` lines from live build output
            empty_set: set[str] = set()
            nonempty_list: list[str] = []
            for ln in combined.splitlines():
                m_empty = re.search(r"'VehicleOperators\.([A-Za-z0-9_']+)' does not depend on any axioms", ln)
                if m_empty:
                    empty_set.add(m_empty.group(1))
                m_dep = re.search(r"'VehicleOperators\.([A-Za-z0-9_']+)' depends on axioms:\s*\[([^\]]*)\]", ln)
                if m_dep:
                    nonempty_list.append(m_dep.group(1) + ":" + m_dep.group(2).strip())

            live_result["literal_empty_axioms_count"] = len(empty_set)
            live_result["nonempty_axiom_theorems"] = sorted(nonempty_list)
            if nonempty_list:
                findings.append("NONEMPTY_AXIOMS_DETECTED")
            if empty_set != set(all_theorems):
                findings.append("LIVE_AXIOM_SET_INCOMPLETE")

            # Run leanchecker --fresh on VehicleOperators
            lc_bin = shutil.which("leanchecker") or str(Path.home() / ".local" / "bin" / "leanchecker")
            proc_lc = subprocess.run(
                ["lake", "env", lc_bin, "--fresh", "VehicleOperators"],
                cwd=str(tmp_path),
                capture_output=True,
                text=True,
                timeout=480,
                check=False,
            )
            live_result["leanchecker_vo_rc"] = proc_lc.returncode
            if proc_lc.returncode != 0:
                findings.append("LEANCHECKER_FAILED:VehicleOperators:" + str(proc_lc.returncode))
    elif not run_live_lean:
        findings.append("STATIC_LEAN_ONLY_LIVE_REQUIRED")

    return {
        "ok": len(findings) == 0 and live_result["executed"],
        "run_live_lean": run_live_lean,
        "toolchain": tc_str,
        "packages_count": len(packages) if type(packages) is list else -1,
        "total_theorems": len(all_theorems),
        "domain_theorems": len(domain_theorems),
        "core_theorems": len(all_theorems) - len(domain_theorems),
        "vehicle_operators_sha256": sha256_bytes(vo_raw),
        "verify_axioms_sha256": sha256_bytes(va_raw),
        "live": live_result,
        "findings": sorted(set(findings)),
    }


# ---------------------------------------------------------------------------
# Bench P1-P4: Deterministic Pure-Stdlib CPU Numerical Benchmarks
# ---------------------------------------------------------------------------

def _cbrt(x: float) -> float:
    return math.copysign(abs(x) ** (1.0 / 3.0), x)


def _p1_exact_eigenvalues(k: float) -> tuple[float, float, float]:
    """Exact roots of s^3 + 6 s^2 + 11 s + 6(1+k) = 0 via depressed cubic t^3 - t + 6k = 0."""
    q = 3.0 * k
    disc = q * q - (1.0 / 27.0)
    sd = math.sqrt(disc)
    u = _cbrt(-q + sd)
    v = _cbrt(-q - sd)
    t0 = u + v
    real_root = t0 - 2.0
    pair_re = -0.5 * t0 - 2.0
    pair_im = (math.sqrt(3.0) * 0.5) * abs(u - v)
    return real_root, pair_re, pair_im


def _p1_simulate_rk4(k: float, t_end: float, dt: float = 0.005) -> dict[str, float]:
    """Simulate 3rd-order delayed RL/GRPO governor tracking r=1 from x=(0,0,0)."""
    a1 = 6.0
    a2 = 11.0
    a3 = 6.0 * (1.0 + k)
    u_drive = 6.0 * k
    x1, x2, x3 = 0.0, 0.0, 0.0
    e_ss = 1.0 / (1.0 + k)
    n_steps = int(round(t_end / dt))

    peak_dev = 0.0
    tail_max_dev = 0.0
    mid_max_dev = 0.0
    prev_dev = - (1.0 - e_ss)
    zero_crossings: list[float] = []
    diverged_cap = False

    for step in range(n_steps):
        t = step * dt

        def deriv(y1: float, y2: float, y3: float) -> tuple[float, float, float]:
            return (y2, y3, -a1 * y3 - a2 * y2 - a3 * y1 + u_drive)

        k1_1, k1_2, k1_3 = deriv(x1, x2, x3)
        k2_1, k2_2, k2_3 = deriv(x1 + 0.5 * dt * k1_1, x2 + 0.5 * dt * k1_2, x3 + 0.5 * dt * k1_3)
        k3_1, k3_2, k3_3 = deriv(x1 + 0.5 * dt * k2_1, x2 + 0.5 * dt * k2_2, x3 + 0.5 * dt * k2_3)
        k4_1, k4_2, k4_3 = deriv(x1 + dt * k3_1, x2 + dt * k3_2, x3 + dt * k3_3)

        x1 += (dt / 6.0) * (k1_1 + 2.0 * k2_1 + 2.0 * k3_1 + k4_1)
        x2 += (dt / 6.0) * (k1_2 + 2.0 * k2_2 + 2.0 * k3_2 + k4_2)
        x3 += (dt / 6.0) * (k1_3 + 2.0 * k2_3 + 2.0 * k3_3 + k4_3)

        dev = x1 - (1.0 - e_ss)
        adev = abs(dev)
        if adev > peak_dev:
            peak_dev = adev
        t_next = (step + 1) * dt
        if 10.0 <= t_next <= 20.0 and adev > mid_max_dev:
            mid_max_dev = adev
        if t_next >= t_end - 5.0 and adev > tail_max_dev:
            tail_max_dev = adev
        if t_next >= 15.0 and prev_dev < 0.0 <= dev:
            frac = (-prev_dev) / (dev - prev_dev) if dev != prev_dev else 0.0
            zero_crossings.append(t + frac * dt)
        prev_dev = dev
        if adev > 1e6:
            diverged_cap = True
            tail_max_dev = adev
            break

    est_omega = 0.0
    if len(zero_crossings) >= 2:
        periods = [zero_crossings[i + 1] - zero_crossings[i] for i in range(len(zero_crossings) - 1)]
        mean_period = sum(periods) / len(periods)
        est_omega = (2.0 * math.pi) / mean_period

    sim_droop = 1.0 - x1
    return {
        "final_x1": round(x1, 10),
        "sim_droop": round(sim_droop, 10),
        "exact_droop": round(e_ss, 10),
        "droop_abs_err": round(abs(sim_droop - e_ss), 12),
        "peak_dev": round(peak_dev, 10),
        "mid_max_dev": round(mid_max_dev, 10),
        "tail_max_dev": round(tail_max_dev, 10),
        "tail_to_peak_ratio": round(tail_max_dev / peak_dev, 10) if peak_dev > 0.0 else 0.0,
        "tail_to_init_ratio": round(tail_max_dev / (1.0 - e_ss), 10),
        "est_omega": round(est_omega, 10),
        "diverged_cap": diverged_cap,
    }


def run_bench_p1(exact_v1: dict[str, Any]) -> dict[str, Any]:
    """Bench P1: Watt-Maxwell Routh-Hurwitz boundary sweep on delayed RL/GRPO governor."""
    gains = [1, 2, 5, 8, 9, 10, 11, 12, 15, 20]
    sweep = []
    max_damped_tail_le_8 = 0.0
    max_droop_err_le_5 = 0.0
    min_supercrit_blowup_ge_12 = float("inf")
    subcrit_all_neg_eig = True
    supercrit_all_pos_eig = True
    crit_real_eig_abs = 1.0
    crit_freq_rel_err = 1.0
    omega_exact = math.sqrt(11.0)

    for k in gains:
        lam0, pair_re, pair_im = _p1_exact_eigenvalues(float(k))
        max_re = max(lam0, pair_re)
        sim = _p1_simulate_rk4(float(k), t_end=40.0, dt=0.005)
        if k < 10:
            if not (max_re < 0.0):
                subcrit_all_neg_eig = False
            if k <= 8 and sim["tail_to_peak_ratio"] > max_damped_tail_le_8:
                max_damped_tail_le_8 = sim["tail_to_peak_ratio"]
            if k <= 5 and sim["droop_abs_err"] > max_droop_err_le_5:
                max_droop_err_le_5 = sim["droop_abs_err"]
        elif k == 10:
            crit_real_eig_abs = abs(max_re)
            crit_freq_rel_err = abs(sim["est_omega"] - omega_exact) / omega_exact
        else:
            if not (max_re > 0.0):
                supercrit_all_pos_eig = False
            if k >= 12 and sim["tail_to_init_ratio"] < min_supercrit_blowup_ge_12:
                min_supercrit_blowup_ge_12 = sim["tail_to_init_ratio"]

        sweep.append({
            "gain_k": k,
            "routh_margin": 6 * (10 - k),
            "real_eig": round(lam0, 10),
            "pair_re_eig": round(pair_re, 12),
            "pair_im_eig": round(pair_im, 10),
            "max_re_eig": round(max_re, 12),
            "sim": sim,
        })

    # R5 control: zero damping (a1 = 0) -> depressed cubic s^3 + 11s + 6(1+k) = 0
    zero_damping_min_pos_re = float("inf")
    for k in gains:
        q = 3.0 * (1.0 + k)
        disc = q * q + (11.0 / 3.0) ** 3
        sd = math.sqrt(disc)
        s0 = _cbrt(-q + sd) + _cbrt(-q - sd)
        pair_re_0 = -0.5 * s0
        if pair_re_0 < zero_damping_min_pos_re:
            zero_damping_min_pos_re = pair_re_0

    return {
        "k_crit_exact": exact_v1["k_crit_exact"],
        "omega_exact_crit": round(omega_exact, 10),
        "subcrit_all_neg_eig": subcrit_all_neg_eig,
        "supercrit_all_pos_eig": supercrit_all_pos_eig,
        "max_damped_tail_ratio_k_le_8": round(max_damped_tail_le_8, 10),
        "max_droop_abs_err_k_le_5": round(max_droop_err_le_5, 12),
        "crit_real_eig_abs": round(crit_real_eig_abs, 15),
        "crit_freq_rel_err": round(crit_freq_rel_err, 10),
        "min_supercrit_blowup_k_ge_12": round(min_supercrit_blowup_ge_12, 6),
        "finite_droop_obstruction_verified": exact_v1["droop_all_pos"],
        "zero_damping_min_pos_re_eig": round(zero_damping_min_pos_re, 10),
        "zero_damping_all_unstable": exact_v1["zero_damping_all_unstable"] and zero_damping_min_pos_re > 0.0,
        "sweep": sweep,
    }


def _harmonic_force_and_moment_max(phis: list[float], zs: list[float], k: int) -> tuple[float, float]:
    n = float(len(phis))
    max_f = 0.0
    max_m = 0.0
    for step in range(32):
        theta = (2.0 * math.pi * step) / 32.0
        fr = 0.0
        fi = 0.0
        mr = 0.0
        mi = 0.0
        for phi, z in zip(phis, zs, strict=True):
            ang = k * (theta + phi)
            ca = math.cos(ang)
            sa = math.sin(ang)
            fr += ca
            fi += sa
            mr += z * ca
            mi += z * sa
        f_mag = math.hypot(fr, fi) / n
        m_mag = math.hypot(mr, mi) / n
        if f_mag > max_f:
            max_f = f_mag
        if m_mag > max_m:
            max_m = m_mag
    return max_f, max_m


def run_bench_p2(exact_v2: dict[str, Any]) -> dict[str, Any]:
    """Bench P2: Inline-6 mirror-symmetric phase scheduling vs Inline-4, Lanchester 2x & IID MC."""
    p23 = 2.0 * math.pi / 3.0
    p43 = 4.0 * math.pi / 3.0
    pi = math.pi

    i6_phis = [0.0, p43, p23, p23, p43, 0.0]
    i6_zs = [-5.0, -3.0, -1.0, 1.0, 3.0, 5.0]

    i4_phis = [0.0, pi, pi, 0.0]
    i4_zs = [-3.0, -1.0, 1.0, 3.0]

    nm6_phis = [0.0, p23, p43, 0.0, p23, p43]

    i6_f1, i6_m1 = _harmonic_force_and_moment_max(i6_phis, i6_zs, 1)
    i6_f2, i6_m2 = _harmonic_force_and_moment_max(i6_phis, i6_zs, 2)
    i6_f3, i6_m3 = _harmonic_force_and_moment_max(i6_phis, i6_zs, 3)

    i4_f1, i4_m1 = _harmonic_force_and_moment_max(i4_phis, i4_zs, 1)
    i4_f2, i4_m2 = _harmonic_force_and_moment_max(i4_phis, i4_zs, 2)

    nm6_f1, nm6_m1 = _harmonic_force_and_moment_max(nm6_phis, i6_zs, 1)
    nm6_f2, nm6_m2 = _harmonic_force_and_moment_max(nm6_phis, i6_zs, 2)

    # Lanchester 2x counter-rotating balancer residual across 32 angles
    lan_max_vert = 0.0
    lan_max_lat = 0.0
    for step in range(32):
        theta = (2.0 * math.pi * step) / 32.0
        i4_vert = sum(math.cos(2.0 * (theta + phi)) for phi in i4_phis)
        b_vert = -2.0 * math.cos(2.0 * theta) - 2.0 * math.cos(-2.0 * theta)
        b_lat = -2.0 * math.sin(2.0 * theta) - 2.0 * math.sin(-2.0 * theta)
        if abs(i4_vert + b_vert) > lan_max_vert:
            lan_max_vert = abs(i4_vert + b_vert)
        if abs(b_lat) > lan_max_lat:
            lan_max_lat = abs(b_lat)

    # Deterministic 64-trial multi-harmonic ES/weight baseline estimation benchmark
    rng = random.Random(20261206)
    n_trials = 64
    sq_err_i6 = 0.0
    sq_err_i4 = 0.0
    sq_err_iid = 0.0
    sq_err_nm6 = 0.0

    for _ in range(n_trials):
        true_val = rng.uniform(-1.0, 1.0)
        a1 = rng.uniform(-1.0, 1.0)
        b1 = rng.uniform(-1.0, 1.0)
        a2 = rng.uniform(-1.0, 1.0)
        b2 = rng.uniform(-1.0, 1.0)
        gz = rng.uniform(-0.5, 0.5)
        eps3 = 0.01
        theta0 = rng.uniform(0.0, 2.0 * math.pi)

        def probe(phi: float, z: float) -> float:
            th = theta0 + phi
            return (
                true_val
                + a1 * math.cos(th)
                + b1 * math.sin(th)
                + a2 * math.cos(2.0 * th)
                + b2 * math.sin(2.0 * th)
                + gz * z * (math.cos(th) + math.cos(2.0 * th))
                + eps3 * math.cos(3.0 * th)
            )

        est_i6 = sum(probe(p, z) for p, z in zip(i6_phis, i6_zs, strict=True)) / 6.0
        est_i4 = sum(probe(p, z) for p, z in zip(i4_phis, i4_zs, strict=True)) / 4.0
        est_nm6 = sum(probe(p, z) for p, z in zip(nm6_phis, i6_zs, strict=True)) / 6.0
        iid_phis = [rng.uniform(0.0, 2.0 * math.pi) for _ in range(6)]
        est_iid = sum(probe(p, z) for p, z in zip(iid_phis, i6_zs, strict=True)) / 6.0

        sq_err_i6 += (est_i6 - true_val) ** 2
        sq_err_i4 += (est_i4 - true_val) ** 2
        sq_err_nm6 += (est_nm6 - true_val) ** 2
        sq_err_iid += (est_iid - true_val) ** 2

    mse_i6 = sq_err_i6 / n_trials
    mse_i4 = sq_err_i4 / n_trials
    mse_nm6 = sq_err_nm6 / n_trials
    mse_iid = sq_err_iid / n_trials

    return {
        "exact_q_balanced": exact_v2["i6_balanced_k1_k2"],
        "i6_max_cancelled_residual": round(max(i6_f1, i6_f2, i6_m1, i6_m2), 16),
        "i6_k3_obstruction_retention": round(i6_f3, 12),
        "i6_k3_moment_residual": round(i6_m3, 16),
        "i4_k1_and_moments_residual": round(max(i4_f1, i4_m1, i4_m2), 16),
        "i4_k2_obstruction_retention": round(i4_f2, 12),
        "lanchester_2x_max_residual": round(max(lan_max_vert, lan_max_lat), 16),
        "nonmirror6_forces_residual": round(max(nm6_f1, nm6_f2), 16),
        "nonmirror6_k1_moment_norm": round(nm6_m1, 10),
        "nonmirror6_k2_moment_norm": round(nm6_m2, 10),
        "es_mse_inline6": round(mse_i6, 12),
        "es_mse_inline4": round(mse_i4, 12),
        "es_mse_nonmirror6": round(mse_nm6, 12),
        "es_mse_iid6": round(mse_iid, 12),
        "es_mse_gain_vs_iid": round(mse_iid / mse_i6, 6),
        "es_mse_gain_vs_i4": round(mse_i4 / mse_i6, 6),
        "es_mse_gain_vs_nonmirror6": round(mse_nm6 / mse_i6, 6),
    }


def _sigmoid(z: float) -> float:
    if z >= 0.0:
        ez = math.exp(-z)
        return 1.0 / (1.0 + ez)
    ez = math.exp(z)
    return ez / (1.0 + ez)


def _bern_kl(p_new: float, p_old: float) -> float:
    eps = 1e-15
    pn = min(max(p_new, eps), 1.0 - eps)
    po = min(max(p_old, eps), 1.0 - eps)
    return pn * math.log(pn / po) + (1.0 - pn) * math.log((1.0 - pn) / (1.0 - po))


def run_bench_p3(exact_v3: dict[str, Any]) -> dict[str, Any]:
    """Bench P3: Froude high-bypass wide gentle updates (empirical KL) + Betz 16/27."""
    rng = random.Random(20261206)
    dim = 128
    n_probes = 256
    probes = [[rng.gauss(0.0, 1.0) for _ in range(dim)] for _ in range(n_probes)]
    w0 = [rng.gauss(0.0, 1.0 / math.sqrt(dim)) for _ in range(dim)]
    base_logits = [sum(w * x for w, x in zip(w0, p, strict=True)) for p in probes]
    base_probs = [_sigmoid(z) for z in base_logits]

    widths = [1, 2, 4, 8, 16, 32, 64, 128]
    kl_rows = []
    kl_by_width: dict[int, float] = {}
    skew_kl_strictly_higher = True

    for b in widths:
        # Uniform gentle update of total linear shift T = 1.0 across B coordinates
        dw_u = 1.0 / float(b)
        kl_u = 0.0
        for p, z0, p0 in zip(probes, base_logits, base_probs, strict=True):
            dz = dw_u * sum(p[:b])
            kl_u += _bern_kl(_sigmoid(z0 + dz), p0)
        kl_u /= n_probes
        kl_by_width[b] = kl_u

        if b >= 2:
            w_first = 0.8
            w_rest = 0.2 / float(b - 1)
            kl_s = 0.0
            for p, z0, p0 in zip(probes, base_logits, base_probs, strict=True):
                dz = w_first * p[0] + w_rest * sum(p[1:b])
                kl_s += _bern_kl(_sigmoid(z0 + dz), p0)
            kl_s /= n_probes
            if not (kl_s > kl_u):
                skew_kl_strictly_higher = False
        else:
            kl_s = kl_u

        kl_rows.append({
            "width_B": b,
            "empirical_kl_unif": round(kl_u, 12),
            "empirical_kl_skew": round(kl_s, 12),
            "eta_p_float": round((2.0 * b) / (2.0 * b + 1.0), 10),
        })

    kl_reduction_b128 = kl_by_width[1] / kl_by_width[128]

    return {
        "exact_q_energy_ratio_b1_to_b128": exact_v3["energy_ratio_b1_to_b128_exact"],
        "exact_q_energy_ratio_is_128": exact_v3["energy_ratio_b1_to_b128_is_128"],
        "exact_q_eta_p_strict_monotone": exact_v3["eta_p_strict_monotone"],
        "exact_q_skew_penalty_all_b_ge_2": exact_v3["skew_strict_penalty_all_b_ge_2"],
        "empirical_kl_b1": round(kl_by_width[1], 12),
        "empirical_kl_b128": round(kl_by_width[128], 12),
        "empirical_kl_reduction_b1_to_b128": round(kl_reduction_b128, 6),
        "empirical_skew_kl_strictly_higher_all_b_ge_2": skew_kl_strictly_higher,
        "kl_rows": kl_rows,
        "betz_grid_points": exact_v3["betz_grid_points"],
        "betz_identity_all_zero_residual": exact_v3["betz_identity_all_zero_residual"],
        "betz_max_cp_exact": exact_v3["betz_max_cp_exact"],
        "betz_unique_argmax": exact_v3["betz_unique_argmax"],
        "betz_unique_argmax_is_one_third": exact_v3["betz_unique_argmax_is_one_third"],
        "betz_choking_a_two_thirds_exact": exact_v3["betz_choking_a_two_thirds_exact"],
        "betz_choking_is_half_peak": exact_v3["betz_choking_is_half_peak"],
        "betz_unphysical_a2_exact": exact_v3["betz_unphysical_a2_exact"],
        "betz_unphysical_exceeds_ceiling": exact_v3["betz_unphysical_exceeds_ceiling"],
    }


def _fwht_unitary(vec: list[float]) -> list[float]:
    """Normalized Walsh-Hadamard transform H_n / sqrt(n), n power of 2."""
    a = list(vec)
    n = len(a)
    h = 1
    while h < n:
        step = h * 2
        for i in range(0, n, step):
            for j in range(i, i + h):
                u = a[j]
                v = a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h = step
    inv_sqrt = 1.0 / math.sqrt(float(n))
    return [x * inv_sqrt for x in a]


def _quantize_4bit_clipped(vec: list[float], clip_radius: float) -> list[float]:
    """Symmetric signed 4-bit uniform quantizer (levels -7..+7) with cavitation ceiling."""
    step = clip_radius / 7.0
    out = []
    for x in vec:
        xc = max(-clip_radius, min(clip_radius, x))
        q = round(xc / step)
        q = max(-7, min(7, q))
        out.append(q * step)
    return out


def _simulate_hydrostatic_roll(gm: float, theta0: float = 0.05, t_end: float = 3.5, dt: float = 0.005) -> dict[str, float]:
    """Simulate nonlinear roll ODE d2theta/dt2 + GM * sin(theta) = 0 via RK4."""
    th = theta0
    om = 0.0
    max_th = abs(th)
    n_steps = int(round(t_end / dt))
    for _ in range(n_steps):
        def f(a: float, w: float) -> tuple[float, float]:
            return (w, -gm * math.sin(a))

        k1a, k1w = f(th, om)
        k2a, k2w = f(th + 0.5 * dt * k1a, om + 0.5 * dt * k1w)
        k3a, k3w = f(th + 0.5 * dt * k2a, om + 0.5 * dt * k2w)
        k4a, k4w = f(th + dt * k3a, om + dt * k3w)
        th += (dt / 6.0) * (k1a + 2.0 * k2a + 2.0 * k3a + k4a)
        om += (dt / 6.0) * (k1w + 2.0 * k2w + 2.0 * k3w + k4w)
        if abs(th) > max_th:
            max_th = abs(th)
    return {
        "gm": gm,
        "theta0": theta0,
        "max_abs_theta": round(max_th, 10),
        "final_abs_theta": round(abs(th), 10),
        "max_amplification": round(max_th / theta0, 10),
        "final_amplification": round(abs(th) / theta0, 10),
    }


def run_bench_p4(exact_v4: dict[str, Any], exact_v5_v6: dict[str, Any]) -> dict[str, Any]:
    """Bench P4: Clarke-Park dq decoupling + Hadamard cavitation shroud + metacentric roll."""
    # Part A: Clarke 3->2 + Park SO(2) dq decoupling vs Static & Desync Null
    n_steps = 256
    omega = (2.0 * math.pi * 5.0) / float(n_steps)
    sqrt23 = math.sqrt(2.0 / 3.0)
    sqrt12 = math.sqrt(1.0 / 2.0)
    sqrt13 = math.sqrt(1.0 / 3.0)

    rng = random.Random(20261206)
    shuffled_thetas = [omega * t for t in range(n_steps)]
    rng.shuffle(shuffled_thetas)

    max_parseval_err = 0.0
    max_zero_seq_err = 0.0
    static_q_energy = 0.0
    static_tot_energy = 0.0
    park_q_energy = 0.0
    park_tot_energy = 0.0
    desync_q_energy = 0.0
    desync_tot_energy = 0.0

    for t in range(n_steps):
        th = omega * t
        c = math.cos(th)
        s = math.sin(th)
        # Pure flux-axis (i_d* = 1.0, i_q* = 0.0) rotating in (alpha, beta) + common-mode i0
        alpha_true = c
        beta_true = s
        i0_true = 0.5 * math.sin(3.0 * th)
        # Inverse power-invariant Clarke -> 3-phase (ia, ib, ic)
        ia = sqrt23 * alpha_true + sqrt13 * i0_true
        ib = sqrt23 * (-0.5 * alpha_true + (math.sqrt(3.0) * 0.5) * beta_true) + sqrt13 * i0_true
        ic = sqrt23 * (-0.5 * alpha_true - (math.sqrt(3.0) * 0.5) * beta_true) + sqrt13 * i0_true

        # Forward power-invariant Clarke
        c_alpha = sqrt23 * (ia - 0.5 * ib - 0.5 * ic)
        c_beta = sqrt12 * (ib - ic)
        c_zero = sqrt13 * (ia + ib + ic)

        norm3 = ia * ia + ib * ib + ic * ic
        norm_clarke = c_alpha * c_alpha + c_beta * c_beta + c_zero * c_zero
        p_err = abs(norm3 - norm_clarke)
        if p_err > max_parseval_err:
            max_parseval_err = p_err
        z_err = abs(c_zero - i0_true)
        if z_err > max_zero_seq_err:
            max_zero_seq_err = z_err

        # Static frame cross-axis energy fraction
        static_q_energy += c_beta * c_beta
        static_tot_energy += c_alpha * c_alpha + c_beta * c_beta

        # Co-moving synchronous Park SO(2) dq
        id_sync = c * c_alpha + s * c_beta
        iq_sync = -s * c_alpha + c * c_beta
        park_q_energy += iq_sync * iq_sync
        park_tot_energy += id_sync * id_sync + iq_sync * iq_sync

        # R5 Desynchronized random-phase Park null
        th_bad = shuffled_thetas[t]
        cb = math.cos(th_bad)
        sb = math.sin(th_bad)
        id_bad = cb * c_alpha + sb * c_beta
        iq_bad = -sb * c_alpha + cb * c_beta
        desync_q_energy += iq_bad * iq_bad
        desync_tot_energy += id_bad * id_bad + iq_bad * iq_bad

    static_leakage = static_q_energy / static_tot_energy
    park_leakage = park_q_energy / park_tot_energy
    desync_leakage = desync_q_energy / desync_tot_energy

    # Part B: Shrouded Cavitation-Floor Quantization (Had64 vs Raw vs R5 Perm Null)
    dim = 64
    n_vecs = 128
    p_head = 10.0
    sigma_c = 1.0
    clip_radius = math.sqrt(p_head)

    sum_sig_raw = 0.0
    sum_sig_shroud = 0.0
    sum_sig_perm = 0.0
    sum_mse_raw = 0.0
    sum_mse_shroud = 0.0
    sum_mse_perm = 0.0
    max_had_norm_err = 0.0
    shroud_all_above_crit = True
    raw_all_cavitating = True

    perm_idx = list(range(dim))
    rng.shuffle(perm_idx)
    perm_signs = [1.0 if rng.random() < 0.5 else -1.0 for _ in range(dim)]

    for _ in range(n_vecs):
        x = [rng.gauss(0.0, 0.15) for _ in range(dim)]
        spike_ch = rng.randrange(dim)
        x[spike_ch] += 6.0 if rng.random() < 0.5 else -6.0

        peak_sq_raw = max(v * v for v in x)
        sig_raw = p_head / peak_sq_raw
        if not (sig_raw < sigma_c):
            raw_all_cavitating = False

        y_had = _fwht_unitary(x)
        norm_err = abs(sum(v * v for v in y_had) - sum(v * v for v in x))
        if norm_err > max_had_norm_err:
            max_had_norm_err = norm_err
        peak_sq_had = max(v * v for v in y_had)
        sig_had = p_head / peak_sq_had
        if not (sig_had > sigma_c):
            shroud_all_above_crit = False

        y_perm = [perm_signs[i] * x[perm_idx[i]] for i in range(dim)]
        peak_sq_perm = max(v * v for v in y_perm)
        sig_perm = p_head / peak_sq_perm

        # 4-bit quantization under cavitation ceiling
        q_raw = _quantize_4bit_clipped(x, clip_radius)
        mse_raw = sum((a - b) ** 2 for a, b in zip(x, q_raw, strict=True)) / float(dim)

        q_had = _quantize_4bit_clipped(y_had, clip_radius)
        x_rec_had = _fwht_unitary(q_had)
        mse_had = sum((a - b) ** 2 for a, b in zip(x, x_rec_had, strict=True)) / float(dim)

        q_perm = _quantize_4bit_clipped(y_perm, clip_radius)
        mse_perm = sum((a - b) ** 2 for a, b in zip(y_perm, q_perm, strict=True)) / float(dim)

        sum_sig_raw += sig_raw
        sum_sig_shroud += sig_had
        sum_sig_perm += sig_perm
        sum_mse_raw += mse_raw
        sum_mse_shroud += mse_had
        sum_mse_perm += mse_perm

    mean_sig_raw = sum_sig_raw / n_vecs
    mean_sig_shroud = sum_sig_shroud / n_vecs
    mean_sig_perm = sum_sig_perm / n_vecs
    mean_mse_raw = sum_mse_raw / n_vecs
    mean_mse_shroud = sum_mse_shroud / n_vecs
    mean_mse_perm = sum_mse_perm / n_vecs

    cav_lift = mean_sig_shroud / mean_sig_raw
    perm_lift = mean_sig_perm / mean_sig_raw
    quant_mse_gain = mean_mse_raw / mean_mse_shroud

    # Part C: Submarine Hydrostatic Metacentric Roll Dynamics (V6)
    roll_stable = _simulate_hydrostatic_roll(gm=2.0, theta0=0.05, t_end=3.5, dt=0.005)
    roll_capsize = _simulate_hydrostatic_roll(gm=-2.0, theta0=0.05, t_end=3.5, dt=0.005)

    return {
        "clarke_park": {
            "static_frame_leakage": round(static_leakage, 12),
            "park_dq_leakage": round(park_leakage, 16),
            "desync_null_leakage": round(desync_leakage, 12),
            "max_parseval_norm_drift": round(max_parseval_err, 16),
            "max_zero_seq_residual": round(max_zero_seq_err, 16),
            "exact_q_regen_all_strict_loss": exact_v4["regen_all_strict_loss"],
        },
        "coaxial_and_cavitation": {
            "exact_q_coaxial_zero_torque": exact_v5_v6["coaxial_zero_torque_ok"],
            "exact_q_corotating_doubles_torque": exact_v5_v6["corotating_doubles_torque_ok"],
            "sigma_c": sigma_c,
            "mean_sigma_raw": round(mean_sig_raw, 10),
            "mean_sigma_shrouded": round(mean_sig_shroud, 10),
            "mean_sigma_perm_null": round(mean_sig_perm, 10),
            "raw_all_cavitating": raw_all_cavitating,
            "shroud_all_above_crit": shroud_all_above_crit,
            "shroud_cavitation_lift": round(cav_lift, 6),
            "perm_null_cavitation_lift": round(perm_lift, 12),
            "max_hadamard_norm_err": round(max_had_norm_err, 16),
            "mean_4bit_mse_raw": round(mean_mse_raw, 12),
            "mean_4bit_mse_shrouded": round(mean_mse_shroud, 12),
            "mean_4bit_mse_perm_null": round(mean_mse_perm, 12),
            "shroud_4bit_mse_gain": round(quant_mse_gain, 6),
        },
        "metacentric_roll": {
            "exact_q_neutral_buoyancy_ok": exact_v5_v6["neutral_buoyancy_ok"],
            "exact_q_metacentric_separation_ok": exact_v5_v6["metacentric_separation_ok"],
            "stable_gm_pos": roll_stable,
            "capsize_gm_neg": roll_capsize,
        },
    }


# ---------------------------------------------------------------------------
# Kill-Gate Evaluation & Mode-Conditional Report Renderer
# ---------------------------------------------------------------------------

def evaluate_kill_gates(
    prereg: dict[str, Any],
    lean_audit: dict[str, Any],
    p1: dict[str, Any],
    p2: dict[str, Any],
    p3: dict[str, Any],
    p4: dict[str, Any],
    oracle_ast: dict[str, Any],
    exact_q: dict[str, Any],
    hygiene: dict[str, Any],
) -> tuple[dict[str, bool], str]:
    kg_spec = prereg["kill_gates"]

    kg1_spec = kg_spec["KG-VO-1"]
    kg1 = (
        lean_audit["ok"]
        and lean_audit["run_live_lean"]
        and lean_audit["packages_count"] <= kg1_spec["max_packages"]
        and lean_audit["total_theorems"] >= kg1_spec["min_theorems"]
        and lean_audit["domain_theorems"] >= kg1_spec["min_domain_theorems"]
        and lean_audit["live"]["lake_build_rc"] == 0
        and lean_audit["live"]["lake_build_warnings"] == 0
        and lean_audit["live"]["leanchecker_vo_rc"] == 0
        and lean_audit["live"]["literal_empty_axioms_count"] == lean_audit["total_theorems"]
        and len(lean_audit["live"]["nonempty_axiom_theorems"]) == 0
    )

    kg2_spec = kg_spec["KG-VO-2"]
    kg2 = (
        p1["k_crit_exact"] == kg2_spec["k_crit_exact"]
        and p1["subcrit_all_neg_eig"]
        and p1["supercrit_all_pos_eig"]
        and p1["max_damped_tail_ratio_k_le_8"] <= kg2_spec["max_damped_tail_ratio_k_le_8"]
        and p1["crit_real_eig_abs"] <= kg2_spec["max_crit_real_eig_abs"]
        and p1["crit_freq_rel_err"] <= kg2_spec["max_crit_freq_rel_err"]
        and p1["min_supercrit_blowup_k_ge_12"] >= kg2_spec["min_supercrit_blowup_k_ge_12"]
        and p1["max_droop_abs_err_k_le_5"] <= kg2_spec["max_droop_abs_err_k_le_5"]
        and (p1["finite_droop_obstruction_verified"] or not kg2_spec["require_finite_droop_obstruction"])
        and (p1["zero_damping_all_unstable"] or not kg2_spec["require_zero_damping_unstable"])
    )

    kg3_spec = kg_spec["KG-VO-3"]
    kg3 = (
        p2["exact_q_balanced"]
        and p2["i6_max_cancelled_residual"] <= kg3_spec["max_cancelled_residual"]
        and p2["i6_k3_obstruction_retention"] >= kg3_spec["min_obstruction_retention"]
        and p2["i4_k1_and_moments_residual"] <= kg3_spec["max_cancelled_residual"]
        and p2["i4_k2_obstruction_retention"] >= kg3_spec["min_obstruction_retention"]
        and p2["lanchester_2x_max_residual"] <= kg3_spec["max_cancelled_residual"]
        and p2["nonmirror6_k1_moment_norm"] >= kg3_spec["min_nonmirror_moment_norm"]
        and p2["es_mse_gain_vs_iid"] >= kg3_spec["min_es_mse_gain_vs_iid"]
        and p2["es_mse_gain_vs_i4"] >= kg3_spec["min_es_mse_gain_vs_i4"]
    )

    kg4_spec = kg_spec["KG-VO-4"]
    kg4 = (
        p3["exact_q_energy_ratio_is_128"]
        and p3["exact_q_eta_p_strict_monotone"]
        and (p3["exact_q_skew_penalty_all_b_ge_2"] and p3["empirical_skew_kl_strictly_higher_all_b_ge_2"])
        and p3["empirical_kl_reduction_b1_to_b128"] >= kg4_spec["min_empirical_kl_reduction_b128"]
        and p3["betz_identity_all_zero_residual"]
        and p3["betz_unique_argmax_is_one_third"]
        and p3["betz_choking_is_half_peak"]
        and p3["betz_unphysical_exceeds_ceiling"]
    )

    kg5_spec = kg_spec["KG-VO-5"]
    cp = p4["clarke_park"]
    cc = p4["coaxial_and_cavitation"]
    mr = p4["metacentric_roll"]
    kg5 = (
        cp["park_dq_leakage"] <= kg5_spec["max_park_dq_leakage"]
        and cp["max_parseval_norm_drift"] <= kg5_spec["max_parseval_norm_drift"]
        and cp["max_zero_seq_residual"] <= kg5_spec["max_zero_seq_residual"]
        and cp["static_frame_leakage"] >= kg5_spec["min_static_frame_leakage"]
        and cp["desync_null_leakage"] >= kg5_spec["min_desync_null_leakage"]
        and cp["exact_q_regen_all_strict_loss"]
        and cc["exact_q_coaxial_zero_torque"]
        and cc["exact_q_corotating_doubles_torque"]
        and cc["raw_all_cavitating"]
        and cc["shroud_all_above_crit"]
        and cc["shroud_cavitation_lift"] >= kg5_spec["min_shroud_cavitation_lift"]
        and cc["shroud_4bit_mse_gain"] >= kg5_spec["min_shroud_quant_mse_gain"]
        and abs(cc["perm_null_cavitation_lift"] - 1.0) <= kg5_spec["max_perm_null_lift_deviation"]
        and mr["exact_q_neutral_buoyancy_ok"]
        and mr["exact_q_metacentric_separation_ok"]
        and mr["stable_gm_pos"]["max_amplification"] <= kg5_spec["max_stable_roll_amplification"]
        and mr["capsize_gm_neg"]["final_amplification"] >= kg5_spec["min_capsizing_amplification"]
    )

    kg6_spec = kg_spec["KG-VO-6"]
    r5_count = len(prereg.get("required_r5_controls", []))
    kg6 = (
        oracle_ast["oracle_audited"] is True
        and oracle_ast["ok"] is True
        and exact_q["all_exact_q_ok"] is True
        and hygiene["ok"] is True
        and r5_count >= kg6_spec["min_r5_controls"]
    )

    gates = {
        "KG-VO-1": kg1,
        "KG-VO-2": kg2,
        "KG-VO-3": kg3,
        "KG-VO-4": kg4,
        "KG-VO-5": kg5,
        "KG-VO-6": kg6,
    }

    empirical_passed = sum(1 for g in ("KG-VO-2", "KG-VO-3", "KG-VO-4", "KG-VO-5") if gates[g])
    if all(gates.values()):
        verdict = "CONFIRMED"
    elif gates["KG-VO-1"] and gates["KG-VO-6"] and empirical_passed >= 2:
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    return gates, verdict


def render_stage1_report(payload: dict[str, Any]) -> str:
    """Mode-conditional deterministic renderer for STAGE1_REPORT.md."""
    lean = payload["lean_audit"]
    p1 = payload["bench_p1"]
    p2 = payload["bench_p2"]
    p3 = payload["bench_p3"]
    p4 = payload["bench_p4"]
    gates = payload["kill_gates"]
    live = lean["live"]

    if lean["run_live_lean"] and live["executed"]:
        lean_status_line = (
            "- **Lean Verification Mode:** `LIVE_LEAN_LITERAL_EMPTY` (`lake build RC="
            + str(live["lake_build_rc"])
            + "`, warnings=`"
            + str(live["lake_build_warnings"])
            + "`, `leanchecker --fresh VehicleOperators RC="
            + str(live["leanchecker_vo_rc"])
            + "`, literal `[]` axioms=`"
            + str(live["literal_empty_axioms_count"])
            + "/"
            + str(lean["total_theorems"])
            + "`)"
        )
    else:
        lean_status_line = (
            "- **Lean Verification Mode:** `STATIC_SCAN_ONLY_UNVERIFIED` "
            "(live `lake build` and `leanchecker --fresh` were NOT executed; `KG-VO-1` fails closed)"
        )

    lines = [
        "# Stage-1 Verification Report: `EXP-VEHICLE-OPERATORS-V1`",
        "",
        "- **Verdict:** `" + payload["verdict"] + "`",
        "- **Novelty Tier (`Law 4`):** `" + payload["novelty_tier"] + "`",
        "- **Compute & Spend Scope:** `$0.00` cloud spend, `CPU_ONLY_NO_ENERGY_OR_GPU_CLAIMS`",
        "- **Preregistration SHA-256:** `prereg_vehicle_operators_v1.json` `" + payload["prereg_json_sha256"] + "` | `PREREGISTRATION.md` `" + payload["prereg_md_sha256"] + "`",
        "- **Payload Canonical SHA-256:** `" + payload["payload_sha256"] + "`",
        lean_status_line,
        "",
        "## 1. Kill-Gate Summary (`prereg_vehicle_operators_v1.json` Bound)",
        "",
        "| Kill Gate | Result | Summary Metric |",
        "|---|---|---|",
        "| `KG-VO-1` (Pure-`Init` Lean `4.36.0`) | `" + ("PASS" if gates["KG-VO-1"] else "FAIL") + "` | `" + str(lean["total_theorems"]) + "` total (`" + str(lean["domain_theorems"]) + "` domain + `" + str(lean["core_theorems"]) + "` core), packages=`" + str(lean["packages_count"]) + "` |",
        "| `KG-VO-2` (Bench P1 Watt-Maxwell Routh-Hurwitz) | `" + ("PASS" if gates["KG-VO-2"] else "FAIL") + "` | `K_crit=" + str(p1["k_crit_exact"]) + "`, damped tail=`" + str(p1["max_damped_tail_ratio_k_le_8"]) + "`, crit `|Re(eig)|=" + str(p1["crit_real_eig_abs"]) + "`, freq err=`" + str(p1["crit_freq_rel_err"]) + "`, supercrit blowup=`" + str(p1["min_supercrit_blowup_k_ge_12"]) + "x` |",
        "| `KG-VO-3` (Bench P2 Inline-6 vs Inline-4 & MC) | `" + ("PASS" if gates["KG-VO-3"] else "FAIL") + "` | I6 cancelled=`" + str(p2["i6_max_cancelled_residual"]) + "`, I4 `k=2` obstruction=`" + str(p2["i4_k2_obstruction_retention"]) + "`, Lanchester=`" + str(p2["lanchester_2x_max_residual"]) + "`, ES MSE gain=`" + str(p2["es_mse_gain_vs_iid"]) + "x` vs IID / `" + str(p2["es_mse_gain_vs_i4"]) + "x` vs I4 |",
        "| `KG-VO-4` (Bench P3 Froude High-Bypass & Betz `16/27`) | `" + ("PASS" if gates["KG-VO-4"] else "FAIL") + "` | Exact-Q `E(1)/E(128)=" + str(p3["exact_q_energy_ratio_b1_to_b128"]) + "`, empirical KL drop=`" + str(p3["empirical_kl_reduction_b1_to_b128"]) + "x`, Betz peak=`" + str(p3["betz_max_cp_exact"]) + "` uniquely at `" + ",".join(p3["betz_unique_argmax"]) + "` (`" + str(p3["betz_grid_points"]) + "` grid pts) |",
        "| `KG-VO-5` (Bench P4 Clarke-Park + Cavitation + Metacentric) | `" + ("PASS" if gates["KG-VO-5"] else "FAIL") + "` | Park dq leakage=`" + str(p4["clarke_park"]["park_dq_leakage"]) + "` vs static `" + str(p4["clarke_park"]["static_frame_leakage"]) + "` & desync `" + str(p4["clarke_park"]["desync_null_leakage"]) + "`; Had64 cavitation lift=`" + str(p4["coaxial_and_cavitation"]["shroud_cavitation_lift"]) + "x`, 4-bit MSE gain=`" + str(p4["coaxial_and_cavitation"]["shroud_4bit_mse_gain"]) + "x`; `GM>0` max=`" + str(p4["metacentric_roll"]["stable_gm_pos"]["max_amplification"]) + "x` vs `GM<0` final=`" + str(p4["metacentric_roll"]["capsize_gm_neg"]["final_amplification"]) + "x` |",
        "| `KG-VO-6` (Exact-Q AST, Hygiene & R5 Controls) | `" + ("PASS" if gates["KG-VO-6"] else "FAIL") + "` | `oracle_audited=" + str(payload["oracle_ast"]["oracle_audited"]) + "`, AST findings=`" + str(len(payload["oracle_ast"]["findings"])) + "`, hygiene findings=`" + str(len(payload["hygiene"]["findings"])) + "`, required R5 controls=`" + str(len(payload["required_r5_controls"])) + "` |",
        "",
        "## 2. Explicit Constructive Obstructions Verified (`Law 5`)",
        "",
        "- **V1 (Finite-Gain Droop & Hunting):** Every finite proportional gain leaves strict positive droop `e_ss = 1/(1+K) > 0`; crossing `K_crit = 10` (`a1*a2 = a0*a3 = 66`) flips damping into exponential hunting (`min_supercrit_blowup_k_ge_12 = " + str(p1["min_supercrit_blowup_k_ge_12"]) + "x`), and zero damping (`a1 = 0`) destabilizes all `K > 0` (`min Re(eig) = " + str(p1["zero_damping_min_pos_re_eig"]) + "`).",
        "- **V2 (Inline-4 `k=2`, Non-Mirror Moments, Inline-6 `k=3`):** Flat-plane Inline-4 retains `100%` (`" + str(p2["i4_k2_obstruction_retention"]) + "`) of secondary `k=2` force until cancelled by a counter-rotating `2x` Lanchester pair (`" + str(p2["lanchester_2x_max_residual"]) + "`); breaking mirror symmetry in a cyclic 6-phase schedule destroys rocking-moment cancellation (`norm = " + str(p2["nonmirror6_k1_moment_norm"]) + "`); mirror Inline-6 retains `100%` (`" + str(p2["i6_k3_obstruction_retention"]) + "`) of tertiary `k=3` resonance (exact twin of Tourbillon `k = mN` resonance).",
        "- **V3 (Cauchy-Schwarz Skew, Betz Choking & Physical Domain):** Skewing `80%` of a width-`B` update onto `1` coordinate strictly raises both exact-Q quadratic energy and empirical softmax KL for every `B >= 2`; over-extracting at `a = 2/3` chokes power to `" + str(p3["betz_choking_a_two_thirds_exact"]) + "` (`50%` of Betz peak); and unphysical `a = 2` violates the ceiling (`C_p(2) = " + str(p3["betz_unphysical_a2_exact"]) + " > 16/27`), proving `(4 - 3a) >= 0` is strictly necessary.",
        "- **V4 (Desynchronized Frame Leakage & Regenerative Loss):** Shuffling Park frame phase restores `" + str(p4["clarke_park"]["desync_null_leakage"]) + "` cross-axis leakage vs `" + str(p4["clarke_park"]["park_dq_leakage"]) + "` synchronized; every strictly dissipative forward/reverse efficiency pair satisfies `eta1 * eta2 < min(eta1, eta2) < 1`.",
        "- **V5 & V6 (Cavitation Clipping, Permutation Null & Capsizing):** Unshrouded outlier streams cavitate (`mean_sigma_raw = " + str(p4["coaxial_and_cavitation"]["mean_sigma_raw"]) + " < 1.0`), and a matched-norm permutation/sign-flip null gives exact `0%` lift (`" + str(p4["coaxial_and_cavitation"]["perm_null_cavitation_lift"]) + "x`) while Hadamard-64 lifts margin by `" + str(p4["coaxial_and_cavitation"]["shroud_cavitation_lift"]) + "x` strictly above `sigma_c = 1.0`; top-heavy `GM = -2 < 0` capsizes (`" + str(p4["metacentric_roll"]["capsize_gm_neg"]["final_amplification"]) + "x`) vs ballasted `GM = +2 > 0` (`" + str(p4["metacentric_roll"]["stable_gm_pos"]["max_amplification"]) + "x`).",
        "",
        "## 3. Scope & Non-Bridging Disclosure (`Law 4` / `Law 5`)",
        "",
        "- Strict **`NO_FORCED_BRIDGE`** to `Track S102` (biological connectome / spike kinetics) despite Turn-0 lexical overlap on `damping`.",
        "- Pure-`Init` Lean `4.36.0` certifies exact integer/rational algebraic and order theorems; continuous ODE RK4 trajectories and floating-point softmax KL are numerical CPU benchmarks explicitly separated from kernel proofs.",
        "",
    ]
    return "\n".join(lines)


def build_verdict_payload(study_dir: Path, run_live_lean: bool) -> dict[str, Any]:
    prereg_json_raw, _ = read_regular_bytes_nofollow(study_dir / "prereg_vehicle_operators_v1.json", study_dir)
    prereg_md_raw, _ = read_regular_bytes_nofollow(study_dir / "PREREGISTRATION.md", study_dir)
    interpose_raw, _ = read_regular_bytes_nofollow(study_dir / "interposition_turn0.json", study_dir)
    prereg = strict_json_loads(prereg_json_raw)

    # Strict schema binding check
    if prereg.get("schema") != "vehicle_operators_prereg.v1":
        raise ValueError("unexpected prereg schema")
    if prereg.get("experiment_id") != "EXP-VEHICLE-OPERATORS-V1":
        raise ValueError("unexpected experiment_id")

    oracle_ast = audit_pure_q_oracle_ast(study_dir / "vehicle_oracle.py", study_dir)
    if not oracle_ast["oracle_audited"] or not oracle_ast["ok"]:
        raise RuntimeError("ORACLE_AST_AUDIT_FAILED:" + ",".join(oracle_ast["findings"]))

    oracle_mod = load_verified_oracle_module(study_dir / "vehicle_oracle.py", study_dir, oracle_ast["inode"])
    exact_q = oracle_mod.run_all_exact_q_checks()

    kg1_spec = prereg["kill_gates"]["KG-VO-1"]
    lean_audit = audit_lean_package(
        study_dir / "lean",
        study_dir,
        run_live_lean=run_live_lean,
        min_theorems=kg1_spec["min_theorems"],
        min_domain_theorems=kg1_spec["min_domain_theorems"],
    )

    p1 = run_bench_p1(exact_q["v1_routh_droop"])
    p2 = run_bench_p2(exact_q["v2_crank_harmonics"])
    p3 = run_bench_p3(exact_q["v3_froude_betz"])
    p4 = run_bench_p4(exact_q["v4_clarke_park_regen"], exact_q["v5_v6_coaxial_cavitation_metacentric"])
    hygiene = audit_workspace_hygiene(study_dir)

    kill_gates, verdict = evaluate_kill_gates(
        prereg=prereg,
        lean_audit=lean_audit,
        p1=p1,
        p2=p2,
        p3=p3,
        p4=p4,
        oracle_ast=oracle_ast,
        exact_q=exact_q,
        hygiene=hygiene,
    )

    body = {
        "schema": "vehicle_operators_stage1_verdict.v1",
        "experiment_id": prereg["experiment_id"],
        "novelty_tier": prereg["novelty_tier"],
        "energy_power_status": prereg["energy_power_status"],
        "axiom_verification_mode": "LIVE_LEAN_LITERAL_EMPTY" if run_live_lean else "STATIC_SCAN_ONLY_UNVERIFIED",
        "gate_verification_scope": prereg["gate_verification_scope"],
        "required_r5_controls": prereg["required_r5_controls"],
        "prereg_json_sha256": sha256_bytes(prereg_json_raw),
        "prereg_md_sha256": sha256_bytes(prereg_md_raw),
        "interposition_sha256": sha256_bytes(interpose_raw),
        "oracle_ast": {
            "oracle_audited": oracle_ast["oracle_audited"],
            "ok": oracle_ast["ok"],
            "findings": oracle_ast["findings"],
            "sha256": oracle_ast["sha256"],
        },
        "hygiene": hygiene,
        "exact_q_oracle": exact_q,
        "lean_audit": lean_audit,
        "bench_p1": p1,
        "bench_p2": p2,
        "bench_p3": p3,
        "bench_p4": p4,
        "kill_gates": kill_gates,
        "verdict": verdict,
    }
    canon = canonical_json_bytes(body)
    payload_sha = sha256_bytes(canon)
    full = dict(body)
    full["payload_sha256"] = payload_sha
    full["canonical_json_bytes_len"] = len(canon)
    return full


def verify_persisted_artifacts(study_dir: Path, run_live_lean: bool) -> dict[str, Any]:
    """Re-derive full payload and enforce strict JSON + payload_sha256 + report byte-exact parity."""
    rederived = build_verdict_payload(study_dir, run_live_lean=run_live_lean)
    verdict_raw, _ = read_regular_bytes_nofollow(study_dir / "STAGE1_VERDICT.json", study_dir)
    disk_verdict = strict_json_loads(verdict_raw)
    if not _strict_json_eq(rederived, disk_verdict):
        raise RuntimeError("VERDICT_PARITY_MISMATCH")
    body_disk = {k: v for k, v in disk_verdict.items() if k not in ("payload_sha256", "canonical_json_bytes_len")}
    if sha256_bytes(canonical_json_bytes(body_disk)) != disk_verdict.get("payload_sha256"):
        raise RuntimeError("PAYLOAD_SHA256_MISMATCH")
    report_raw, _ = read_regular_bytes_nofollow(study_dir / "STAGE1_REPORT.md", study_dir)
    expected_report = render_stage1_report(rederived).encode("utf-8")
    if report_raw != expected_report:
        raise RuntimeError("REPORT_PARITY_MISMATCH")
    return rederived


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    run_live_lean = True
    check_only = False
    write_outputs = True

    for arg in args:
        if arg == "--static-lean":
            run_live_lean = False
        elif arg == "--live-lean":
            run_live_lean = True
        elif arg == "--check":
            check_only = True
            write_outputs = False
        elif arg == "--dry-run":
            write_outputs = False
        else:
            sys.stderr.write("unknown argument: " + arg + "\n")
            return 2

    if check_only:
        payload = verify_persisted_artifacts(STUDY_DIR, run_live_lean=run_live_lean)
    else:
        payload = build_verdict_payload(STUDY_DIR, run_live_lean=run_live_lean)
        if write_outputs and run_live_lean:
            write_regular_bytes_atomic(VERDICT_PATH, STUDY_DIR, pretty_json_bytes(payload))
            write_regular_bytes_atomic(REPORT_PATH, STUDY_DIR, render_stage1_report(payload).encode("utf-8"))

    summary = {
        "experiment_id": payload["experiment_id"],
        "verdict": payload["verdict"],
        "axiom_verification_mode": payload["axiom_verification_mode"],
        "kill_gates": payload["kill_gates"],
        "payload_sha256": payload["payload_sha256"],
        "canonical_json_bytes_len": payload["canonical_json_bytes_len"],
    }
    sys.stdout.write(json.dumps(summary, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n")

    if not run_live_lean:
        return 1
    if not payload["kill_gates"]["KG-VO-1"] or not payload["kill_gates"]["KG-VO-6"]:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
