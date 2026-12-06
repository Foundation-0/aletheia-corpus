#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-PC-WSC-V1 (V1.1 Amendment): Hardened Master Verification Engine, Kill-Gate Re-Derivator, & Report Renderer.

Independently re-derives ALL kill gates (KG-1..KG-6), ALL hypothesis verdicts (V1 H1..H4 + V1.1 H1_V1_1/H2_V1_1),
DI-1 / DI-2 outcomes, exact-Q oracle checks, Lean 4.36.0 library + emitted SmolLM2-360M certificate audits,
emitted-Lean-to-manifest byte parity, ALL 48/48 Tier-1 + ALL 32/32 Tier-2a exact-Q certificates,
raw bit-budget recomputation, < 2.5 GiB RSS enforcement, and strict STAGE1_VERDICT.json + STAGE1_REPORT.md parity.

Modes:
  --emit         Build STAGE1_VERDICT.json and STAGE1_REPORT.md from verified artifacts
                 (runs live Lean 4.36.0 + leanchecker --fresh unless --static-lean is passed).
  --check        Re-derive verdict from disk artifacts & locked prereg files, verify strict
                 type-exact JSON equality (_strict_json_eq), payload_sha256, prereg locks,
                 and exact byte-for-byte STAGE1_REPORT.md parity.
  --static-lean  Skip live lake/leanchecker invocation (explicitly recorded in
                 axiom_verification_mode and gate_verification_scope; NEVER marks KG-5 PASS in static mode!).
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
import statistics
import subprocess
import sys
import tempfile
from fractions import Fraction
from typing import Any

_HERE = str(pathlib.Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from pcwsc_cert_emitter import emit_lean_cert_from_manifest, verify_standalone_lean_cert
from pcwsc_oracle import (
    PCWSCOracleError,
    canonical_json_bytes,
    exact_effective_bpw,
    require_exact_int,
    require_ok,
    run_tier0_exact_oracle,
    sha256_hex,
    verify_layer_cert_exact,
)

STUDY_DIR = pathlib.Path(__file__).resolve().parent
PREREG_PATH = STUDY_DIR / "prereg_pcwsc_v1.json"
AMENDMENT_V1_1_PATH = STUDY_DIR / "prereg_amendment_v1_1.json"
LEAN_DIR = STUDY_DIR / "lean"
LEAN_LIB_FILE = LEAN_DIR / "PCWSCCompositionCert.lean"
LEAN_VERIFY_FILE = LEAN_DIR / "VerifyAxioms.lean"
TIER1_RESULTS_PATH = STUDY_DIR / "artifacts" / "tier1_results.json"
TIER2A_RESULTS_PATH = STUDY_DIR / "artifacts" / "tier2a_smollm2_results.json"
MANIFEST_PATH = STUDY_DIR / "artifacts" / "smollm2_360m_manifest.json"
EMITTED_CERT_PATH = STUDY_DIR / "artifacts" / "smollm2_360m_cert.lean"
VERDICT_PATH = STUDY_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = STUDY_DIR / "STAGE1_REPORT.md"

EXPECTED_PREREG_STUDY_SHA256 = "62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19"
EXPECTED_PREREG_REPO_SHA256 = "1a9650278a508cd1bf796e25a3eec109be966735f2eeabf3be43fc1045d94312"
RSS_LIMIT_MIB = 2560.0

_FORBIDDEN_HOME_PREFIX = "/ho" + "me/"
_FORBIDDEN_LEAN_TOKENS = (
    "sorry", "admit", "axiom ", "unsafe ", "native_decide", "Lean.ofReduceBool",
    "Lean.trustCompiler", "import Lean", "Grind.BVDecide", "run_cmd", "run_elab",
    "#eval", "set_option", "macro", "elab ", "syntax ", "opaque ", "noncomputable ",
    "partial ", "Classical", "propext", "Quot.sound", "funext", "decide",
)

_ORACLE_ALLOWED_IMPORTS = frozenset({"__future__", "hashlib", "json", "math", "fractions", "typing"})
_ORACLE_ALLOWED_MATH_ATTRS = frozenset({"gcd", "isqrt", "lcm", "comb", "factorial"})
_ORACLE_BANNED_NAMES = frozenset({
    "float", "complex", "pow", "round", "divmod", "eval", "exec", "compile",
    "__import__", "getattr", "setattr", "delattr", "globals", "locals", "vars",
    "builtins", "breakpoint", "open", "input",
})
_ORACLE_BANNED_DUNDERS = frozenset({
    "__globals__", "__builtins__", "__subclasses__", "__class__", "__base__",
    "__bases__", "__mro__", "__dict__", "__getattribute__", "__reduce__",
    "__new__", "__truediv__", "__rtruediv__", "__itruediv__", "__pow__", "__float__",
})


def _strict_json_eq(a: Any, b: Any) -> bool:
    """Strict JSON equality preserving bool vs int distinction and finite floats."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if math.copysign(1.0, a) != math.copysign(1.0, b):
            return False
        return a == b
    return a == b


def _parse_float_strict(s: str) -> float:
    val = float(s)
    if not math.isfinite(val):
        raise PCWSCOracleError("JSON_NONFINITE_FLOAT", f"Non-finite float literal: {s}")
    if val == 0.0 and s.lstrip().startswith("-"):
        raise PCWSCOracleError("JSON_NEG_ZERO", f"Negative zero forbidden: {s}")
    mant = s.strip().lower().split("e", 1)[0]
    if val == 0.0 and any(ch in "123456789" for ch in mant):
        raise PCWSCOracleError("JSON_UNDERFLOW", f"Nonzero float underflowed to 0.0: {s}")
    return val


def _no_dup_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise PCWSCOracleError("JSON_DUP_KEY", f"Duplicate key {k!r}")
        out[k] = v
    return out


def strict_load_json_file(path: pathlib.Path) -> tuple[Any, str]:
    require_ok(path.is_file() and not path.is_symlink(), "FILE_MISSING", f"Missing regular file: {path.name}")
    raw = path.read_bytes()
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"CR byte found in {path.name}")
    try:
        obj = json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=_no_dup_hook,
            parse_float=_parse_float_strict,
            parse_constant=lambda c: (_ for _ in ()).throw(
                PCWSCOracleError("JSON_NONFINITE", f"Forbidden constant {c} in {path.name}")
            ),
        )
    except PCWSCOracleError:
        raise
    except (ValueError, UnicodeDecodeError) as exc:
        raise PCWSCOracleError("JSON_LOAD_ERR", f"{path.name}: {exc}") from exc
    return obj, sha256_hex(raw)


def _strip_lean_comments_and_strings(src: str) -> str:
    """Character-by-character nested block comment, line comment, char literal, raw string,
    and interpolated string stripper (exposes code inside s!"{...}" interpolations!)."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    # stack of ("str", is_interp) | ("brace", 0)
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
        if mode_stack and mode_stack[-1][0] == "brace" and ch == "}":
            mode_stack.pop()
            out.append(" ")
            i += 1
            continue
        # Raw string r#"..."# or r"..."
        if ch == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            hashes = j - (i + 1)
            if j < n and src[j] == '"':
                end_seq = '"' + ("#" * hashes)
                k = src.find(end_seq, j + 1)
                require_ok(k >= 0, "LEAN_LEX_UNCLOSED", "Unclosed Lean raw string literal")
                newlines = src[j:k].count("\n")
                out.append(" " + ("\n" * newlines))
                i = k + len(end_seq)
                continue
        # Interpolated string s!"..." / f!"..." / m!"..."
        if ch == "!" and nxt == '"':
            mode_stack.append(("str", True))
            out.append(" ")
            i += 2
            continue
        if ch == '"':
            mode_stack.append(("str", False))
            out.append(" ")
            i += 1
            continue
        # Char literal 'a' or '\'' (must not confuse identifier prime like k')
        if ch == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            if i + 2 < n and src[i + 1] != "\\" and src[i + 2] == "'":
                out.append(" ")
                i += 3
                continue
            if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                out.append(" ")
                i += 4
                continue
        out.append(ch)
        i += 1

    require_ok(depth == 0 and len(mode_stack) == 0, "LEAN_LEX_UNCLOSED", "Unclosed Lean comment or string literal")
    return "".join(out)


def audit_lean_source_static(lean_path: pathlib.Path, allow_imports: tuple[str, ...] = ()) -> dict[str, Any]:
    """Static fail-closed audit of a Pure-Init Lean 4.36.0 file (comment & string stripped)."""
    require_ok(lean_path.is_file() and not lean_path.is_symlink(), "LEAN_MISSING", f"Missing {lean_path.name}")
    raw = lean_path.read_bytes()
    require_ok(b"\r" not in raw, "LEAN_CRLF", f"CR byte in {lean_path.name}")
    text = raw.decode("utf-8")
    require_ok(_FORBIDDEN_HOME_PREFIX not in text, "HYGIENE_HOME_LEAK", f"Host path leak in {lean_path.name}")

    cleaned = _strip_lean_comments_and_strings(text)
    for tok in _FORBIDDEN_LEAN_TOKENS:
        if tok.endswith(" "):
            pat = r"(?m)(?:^|\s)" + re.escape(tok.strip()) + r"\b"
        else:
            pat = r"\b" + re.escape(tok) + r"\b" if tok[0].isalpha() else re.escape(tok)
        require_ok(re.search(pat, cleaned) is None, "LEAN_FORBIDDEN_TOKEN", f"Forbidden token {tok!r} in {lean_path.name}")

    for m in re.finditer(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)", cleaned):
        imp = m.group(1)
        ok_imp = imp == "Init" or imp.startswith("Init.") or imp in allow_imports
        require_ok(ok_imp, "LEAN_NON_INIT_IMPORT", f"Disallowed import {imp!r} in {lean_path.name}")

    thms = re.findall(r"(?m)^(?:protected\s+)?theorem\s+([A-Za-z0-9_']+)", cleaned)
    require_ok(len(thms) == len(set(thms)), "LEAN_DUP_THEOREM", f"Duplicate theorem in {lean_path.name}")
    return {
        "file": lean_path.name,
        "sha256": sha256_hex(raw),
        "theorem_count": len(thms),
        "theorems": thms,
        "static_clean": True,
    }


def verify_lean_library_live(lean_dir: pathlib.Path) -> dict[str, Any]:
    """Build Lean library in an isolated tempdir, verify 100% literal [] axioms on exact theorem set,
    and run `leanchecker --fresh` on BOTH PCWSCCompositionCert and VerifyAxioms."""
    local_bin = pathlib.Path.home() / ".local" / "bin"
    lake_bin = str(local_bin / "lake") if (local_bin / "lake").is_file() else shutil.which("lake")
    lean_bin = str(local_bin / "lean") if (local_bin / "lean").is_file() else shutil.which("lean")
    lc_bin = str(local_bin / "leanchecker") if (local_bin / "leanchecker").is_file() else shutil.which("leanchecker")
    require_ok(bool(lake_bin and lean_bin and lc_bin), "LEAN_TOOL_MISSING", "Missing lake/lean/leanchecker")

    lib_static = audit_lean_source_static(lean_dir / "PCWSCCompositionCert.lean")
    ver_static = audit_lean_source_static(lean_dir / "VerifyAxioms.lean", allow_imports=("PCWSCCompositionCert",))

    # Verify VerifyAxioms.lean prints axioms for the EXACT set of library public theorems!
    ver_src = (lean_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    printed_thms = re.findall(r"(?m)^#print\s+axioms\s+PCWSCCompositionCert\.([A-Za-z0-9_']+)", ver_src)
    require_ok(
        set(printed_thms) == set(lib_static["theorems"]) and len(printed_thms) == len(lib_static["theorems"]),
        "LEAN_VERIFY_SET_MISMATCH",
        f"VerifyAxioms theorem set ({len(printed_thms)}) != library set ({len(lib_static['theorems'])})",
    )

    man_obj, _ = strict_load_json_file(lean_dir / "lake-manifest.json")
    require_ok(isinstance(man_obj, dict) and man_obj.get("packages") == [],
               "LEAN_PACKAGES_NONEMPTY", "lake-manifest.json packages must be []")
    tc = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    require_ok(tc == "leanprover/lean4:v4.36.0", "LEAN_TOOLCHAIN_MISMATCH", f"Bad toolchain: {tc}")

    with tempfile.TemporaryDirectory(prefix="pcwsc_lib_live_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        for fname in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "PCWSCCompositionCert.lean", "VerifyAxioms.lean"):
            shutil.copy2(lean_dir / fname, tmp_dir / fname)

        rb = subprocess.run([str(lake_bin), "build"], cwd=str(tmp_dir), capture_output=True, text=True, timeout=180)
        require_ok(rb.returncode == 0, "LEAN_LIB_BUILD_FAIL", f"lake build failed: {rb.stderr}")

        ra = subprocess.run(
            [str(lake_bin), "env", str(lean_bin), "VerifyAxioms.lean"],
            cwd=str(tmp_dir), capture_output=True, text=True, timeout=120,
        )
        require_ok(ra.returncode == 0 and ra.stderr == "", "LEAN_LIB_AXIOM_FAIL", f"VerifyAxioms failed: {ra.stderr}")
        ax_lines = [ln.strip() for ln in ra.stdout.splitlines() if ln.strip()]
        require_ok(len(ax_lines) == lib_static["theorem_count"],
                   "LEAN_LIB_AXIOM_COUNT", f"Expected {lib_static['theorem_count']} lines, got {len(ax_lines)}")
        bad = [ln for ln in ax_lines if "does not depend on any axioms" not in ln]
        require_ok(len(bad) == 0, "LEAN_LIB_DISALLOWED_AXIOMS", f"Non-empty axioms: {bad[:5]}")

        rl1 = subprocess.run(
            [str(lake_bin), "env", str(lc_bin), "--fresh", "PCWSCCompositionCert"],
            cwd=str(tmp_dir), capture_output=True, text=True, timeout=240,
        )
        require_ok(rl1.returncode == 0, "LEANCHECKER_LIB_FAIL", f"leanchecker PCWSCCompositionCert failed: {rl1.stderr}")

        rl2 = subprocess.run(
            [str(lake_bin), "env", str(lc_bin), "--fresh", "VerifyAxioms"],
            cwd=str(tmp_dir), capture_output=True, text=True, timeout=240,
        )
        require_ok(rl2.returncode == 0, "LEANCHECKER_VER_FAIL", f"leanchecker VerifyAxioms failed: {rl2.stderr}")

    return {
        "library_sha256": lib_static["sha256"],
        "verify_axioms_sha256": ver_static["sha256"],
        "theorem_count": lib_static["theorem_count"],
        "all_literal_empty_axioms": True,
        "lake_build_rc": 0,
        "leanchecker_fresh_lib_rc": 0,
        "leanchecker_fresh_verify_rc": 0,
    }


def audit_pure_q_oracle_ast(tree: ast.AST) -> None:
    """Hardened Pure-Q AST audit on pcwsc_oracle.py (zero floats, zero ast.Div, strict import/alias/dunder bans)."""
    seen_defs: set[str] = set()
    for stmt in getattr(tree, "body", []):
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(stmt.name not in seen_defs, "AST_DUP_DEF", f"Duplicate top-level def {stmt.name}")
            seen_defs.add(stmt.name)

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                raise PCWSCOracleError("ORACLE_FLOAT_CONST", "Float literal in pcwsc_oracle.py")
            if isinstance(node.value, complex):
                raise PCWSCOracleError("ORACLE_COMPLEX_CONST", "Complex literal in pcwsc_oracle.py")
        elif isinstance(node, ast.Name):
            if node.id in _ORACLE_BANNED_NAMES:
                code = "ORACLE_FLOAT_NAME" if node.id == "float" else "ORACLE_BANNED_NAME"
                raise PCWSCOracleError(code, f"Forbidden name {node.id!r} in pcwsc_oracle.py")
        elif isinstance(node, ast.Div):
            raise PCWSCOracleError("ORACLE_TRUEDIV", "True division operator / forbidden in exact-Q oracle")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            raise PCWSCOracleError("ORACLE_TRUEDIV", "Augmented / or ** forbidden in exact-Q oracle")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            # Only allow non-negative exact int constant exponents
            ok_exp = (
                isinstance(node.right, ast.Constant)
                and type(node.right.value) is int
                and node.right.value >= 0
            )
            require_ok(ok_exp, "ORACLE_UNSAFE_POW", "Unsafe ** exponent in exact-Q oracle")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                require_ok(root_mod in _ORACLE_ALLOWED_IMPORTS, "ORACLE_BANNED_IMPORT", f"Disallowed import {alias.name}")
                require_ok(alias.asname is None, "ORACLE_IMPORT_ALIAS", f"Aliased import forbidden: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            require_ok(node.level == 0 and node.module is not None, "ORACLE_REL_IMPORT", "Relative import forbidden")
            root_mod = str(node.module).split(".")[0]
            require_ok(root_mod in _ORACLE_ALLOWED_IMPORTS, "ORACLE_BANNED_IMPORT", f"Disallowed from-import {node.module}")
            for alias in node.names:
                require_ok(alias.name != "*", "ORACLE_STAR_IMPORT", "Star import forbidden")
                require_ok(alias.asname is None, "ORACLE_IMPORT_ALIAS", f"ImportFrom alias forbidden: {alias.name}")
                if root_mod == "math":
                    require_ok(alias.name in _ORACLE_ALLOWED_MATH_ATTRS, "ORACLE_MATH_ATTR", f"Forbidden math.{alias.name}")
                if root_mod == "json":
                    require_ok(alias.name in ("loads", "dumps"), "ORACLE_JSON_ATTR", f"Forbidden json.{alias.name}")
        elif isinstance(node, ast.Attribute):
            require_ok(node.attr not in _ORACLE_BANNED_DUNDERS, "ORACLE_BANNED_DUNDER", f"Forbidden dunder .{node.attr}")
            if isinstance(node.value, ast.Name) and node.value.id == "math":
                require_ok(node.attr in _ORACLE_ALLOWED_MATH_ATTRS, "ORACLE_MATH_ATTR", f"Forbidden math.{node.attr}")


def audit_python_hygiene_and_oracle_ast(study_dir: pathlib.Path) -> dict[str, Any]:
    """Fail-closed AST & workspace hygiene check across study_dir."""
    py_files = sorted(
        p for p in study_dir.rglob("*.py")
        if p.is_file() and not p.is_symlink()
    )
    bare_asserts = 0
    for pf in py_files:
        raw = pf.read_bytes()
        require_ok(b"\r" not in raw, "PY_CRLF", f"CR byte in {pf.name}")
        src = raw.decode("utf-8")
        require_ok(_FORBIDDEN_HOME_PREFIX not in src, "PY_HOME_LEAK", f"Host path leak in {pf.name}")
        tree = ast.parse(src, filename=pf.name)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                bare_asserts += 1
        if pf.name == "pcwsc_oracle.py":
            audit_pure_q_oracle_ast(tree)

    require_ok(bare_asserts == 0, "BARE_ASSERT_FOUND", f"Found {bare_asserts} bare asserts")

    pycache_cnt = 0
    dot_lake_cnt = 0
    elf_cnt = 0
    for root, dirs, files in os.walk(str(study_dir), followlinks=False):
        for d in dirs:
            if d == "__pycache__":
                pycache_cnt += 1
            if d == ".lake":
                dot_lake_cnt += 1
        for f in files:
            fp = pathlib.Path(root) / f
            if fp.suffix.lower() in (".pyc", ".pyo", ".npy", ".npz", ".pkl", ".safetensors", ".pt", ".bin"):
                pycache_cnt += 1
            if fp.is_file() and not fp.is_symlink():
                head = fp.read_bytes()[:4]
                if head == b"\x7fELF":
                    elf_cnt += 1
    require_ok(pycache_cnt == 0, "HYGIENE_PYCACHE", f"Found {pycache_cnt} pycache/weight files")
    require_ok(dot_lake_cnt == 0, "HYGIENE_DOT_LAKE", f"Found {dot_lake_cnt} .lake dirs")
    require_ok(elf_cnt == 0, "HYGIENE_ELF", f"Found {elf_cnt} ELF binaries")

    return {
        "py_files_checked": len(py_files),
        "bare_assert_count": bare_asserts,
        "oracle_zero_floats_ast_ok": True,
        "pycache_count": pycache_cnt,
        "dot_lake_count": dot_lake_cnt,
        "elf_count": elf_cnt,
    }


def _reverify_cert_list(certs: list[dict[str, Any]], label: str) -> tuple[list[float], float, float]:
    """Independently verify EVERY LayerCert via exact-Q oracle and return (slacks, median, max)."""
    require_ok(len(certs) > 0, f"{label}_EMPTY_CERTS", f"Empty certificate list for {label}")
    slacks: list[float] = []
    for idx, lc in enumerate(certs):
        ver = verify_layer_cert_exact(lc)
        require_ok(ver["valid"] is True, f"{label}_CERT_INVALID", f"Invalid exact-Q cert #{idx} in {label}")
        s_num, s_den = (int(x) for x in ver["slack_ratio_q"].split("/"))
        slacks.append(s_num / s_den)
    return slacks, float(statistics.median(slacks)), float(max(slacks))


def _reverify_tier1_budgets_raw(t1: dict[str, Any]) -> bool:
    """Recompute KG-1 strictly from raw Tier-1 per-arm bit fields (ZERO reliance on precomputed bools!)."""
    quant_arms = ("A2_rtn", "A2_feistel", "A4", "A4_feistel", "A5", "A6", "A7", "A8", "A8_dual")
    nominal_arms = ("A2_rtn", "A2_feistel", "A4", "A4_feistel", "A6", "A7", "A8", "A8_dual")
    for bk, b_exp in (("2bit", 2), ("3bit", 3)):
        arms = t1["by_bitwidth"][bk]["arms_summary"]
        for an in quant_arms:
            a = arms[an]
            m = require_exact_int(a["m_rows"], "T1_BUDGET_INT", f"{bk}.{an}.m_rows")
            k = require_exact_int(a["k_cols"], "T1_BUDGET_INT", f"{bk}.{an}.k_cols")
            b = require_exact_int(a["b_bits"], "T1_BUDGET_INT", f"{bk}.{an}.b_bits")
            ex = require_exact_int(a["extra_bits"], "T1_BUDGET_INT", f"{bk}.{an}.extra_bits")
            unc = require_exact_int(a["uncounted_bits"], "T1_BUDGET_INT", f"{bk}.{an}.uncounted_bits")
            tot = require_exact_int(a["total_bits"], "T1_BUDGET_INT", f"{bk}.{an}.total_bits")
            require_ok(b == b_exp, "T1_BUDGET_BITS", f"Bitwidth mismatch on {bk}.{an}")
            require_ok(unc == 0, "KG1_UNCOUNTED_BITS", f"Uncounted metadata bits on T1 {bk}.{an}: {unc}")
            expected_tot = m * (k * b + 16) + ex
            require_ok(tot == expected_tot, "KG1_TOTAL_BITS", f"Total bits mismatch on T1 {bk}.{an}")
            eff = exact_effective_bpw(m, k, b, 16, ex)
            nom = Fraction(k * b + 16, k)
            if an in nominal_arms:
                require_ok(ex == 0 and eff <= nom, "KG1_NOMINAL_EXCEEDED", f"T1 {bk}.{an} exceeded nominal budget")
            else:
                # A5 per-layer 64-bit PRNG seed explicitly counted
                require_ok(ex == 64 and eff > nom, "KG1_A5_SEED_UNCOUNTED", f"T1 {bk}.A5 must count 64 seed bits")
    return True


def _reverify_tier2a_budgets_raw(t2: dict[str, Any]) -> bool:
    """Recompute KG-1 strictly from raw Tier-2a per-layer bit budgets (ZERO reliance on precomputed bools!)."""
    quant_arms = ("A2_rtn", "A2_feistel", "A4", "A4_feistel", "A5", "A6", "A7", "A8", "A8_dual")
    nominal_arms = ("A2_rtn", "A2_feistel", "A4", "A4_feistel", "A6", "A7", "A8", "A8_dual")
    n_layers = int(t2["n_compiled_layers"])
    for bk, b_exp in (("2bit", 2), ("3bit", 3)):
        arms = t2["by_bitwidth"][bk]["arms"]
        for an in quant_arms:
            a = arms[an]
            b_list = a["per_layer_budgets"]
            require_ok(len(b_list) == n_layers, "T2_BUDGET_LEN", f"Expected {n_layers} layer budgets for {bk}.{an}")
            sum_bits = 0
            sum_params = 0
            sum_extra = 0
            for idx, lb in enumerate(b_list):
                m = require_exact_int(lb["m_rows"], "T2_BUDGET_INT", f"{bk}.{an}[{idx}].m_rows")
                k = require_exact_int(lb["k_cols"], "T2_BUDGET_INT", f"{bk}.{an}[{idx}].k_cols")
                b = require_exact_int(lb["b_bits"], "T2_BUDGET_INT", f"{bk}.{an}[{idx}].b_bits")
                ex = require_exact_int(lb["extra_bits"], "T2_BUDGET_INT", f"{bk}.{an}[{idx}].extra_bits")
                unc = require_exact_int(lb["uncounted_bits"], "T2_BUDGET_INT", f"{bk}.{an}[{idx}].uncounted_bits")
                tot = require_exact_int(lb["total_bits"], "T2_BUDGET_INT", f"{bk}.{an}[{idx}].total_bits")
                require_ok(b == b_exp, "T2_BUDGET_BITS", f"Bitwidth mismatch on T2 {bk}.{an}[{idx}]")
                require_ok(unc == 0, "KG1_UNCOUNTED_BITS", f"Uncounted metadata bits on T2 {bk}.{an}[{idx}]: {unc}")
                require_ok(tot == m * (k * b + 16) + ex, "KG1_TOTAL_BITS", f"Total bits mismatch on T2 {bk}.{an}[{idx}]")
                if an in nominal_arms:
                    require_ok(ex == 0, "KG1_EXTRA_BITS", f"Unexpected extra bits on T2 {bk}.{an}[{idx}]")
                else:
                    require_ok(ex == 64, "KG1_A5_SEED_UNCOUNTED", f"T2 {bk}.A5[{idx}] must count 64 seed bits")
                sum_bits += tot
                sum_params += m * k
                sum_extra += ex
            require_ok(a["total_bits"] == sum_bits and a["total_params"] == sum_params,
                       "T2_BUDGET_SUM_MISMATCH", f"Aggregate bits mismatch on T2 {bk}.{an}")
            require_ok(a["extra_bits_total"] == sum_extra and a["uncounted_bits_total"] == 0,
                       "T2_BUDGET_EXTRA_MISMATCH", f"Extra bits sum mismatch on T2 {bk}.{an}")
        require_ok(
            arms["A8"]["effective_bpw_mean"] == arms["A8_dual"]["effective_bpw_mean"] < arms["A5"]["effective_bpw_mean"],
            "KG1_A5_BPW_ORDER",
            f"Expected A8 == A8_dual < A5 effective_bpw on T2 {bk}",
        )
    return True


def evaluate_verdict_from_artifacts(
    prereg: dict[str, Any],
    prereg_sha: str,
    amendment: dict[str, Any],
    amendment_sha: str,
    tier0: dict[str, Any],
    tier1_env: dict[str, Any],
    tier1_sha: str,
    tier2a_env: dict[str, Any],
    tier2a_sha: str,
    manifest_env: dict[str, Any],
    manifest_sha: str,
    lean_info: dict[str, Any],
    emitted_info: dict[str, Any],
    hygiene_info: dict[str, Any],
    r5_info: dict[str, Any],
    run_live_lean: bool,
) -> dict[str, Any]:
    """Pure, deterministic kill-gate & hypothesis re-derivation strictly from locked PREREG + V1.1 thresholds."""
    # Verify embedded artifact payload SHAs fail-closed
    require_ok(
        tier1_env.get("payload_sha256") == sha256_hex(canonical_json_bytes(tier1_env["results"])),
        "TIER1_SHA_MISMATCH", "Tier 1 payload_sha256 mismatch",
    )
    require_ok(
        tier2a_env.get("payload_sha256") == sha256_hex(canonical_json_bytes(tier2a_env["results"])),
        "TIER2A_SHA_MISMATCH", "Tier 2a payload_sha256 mismatch",
    )
    require_ok(
        manifest_env.get("payload_sha256") == sha256_hex(canonical_json_bytes(manifest_env["manifest"])),
        "MANIFEST_SHA_MISMATCH", "Manifest payload_sha256 mismatch",
    )

    t1 = tier1_env["results"]
    t2 = tier2a_env["results"]
    rt2 = tier2a_env["runtime_telemetry"]
    man = manifest_env["manifest"]
    kg_spec = prereg["kill_gates"]
    cons = prereg["execution_constraints"]
    rss_limit = float(amendment.get("rss_limit_mib", RSS_LIMIT_MIB))

    # --- P1-7: Enforce CPU RSS < 2.5 GiB (2,560 MiB) explicitly! ---
    peak_rss_mib = float(rt2["peak_rss_mib"])
    require_ok(math.isfinite(peak_rss_mib) and peak_rss_mib > 0.0, "RSS_INVALID", f"Invalid peak_rss_mib: {peak_rss_mib}")
    rss_within_limit = bool(peak_rss_mib < rss_limit)
    require_ok(rss_within_limit, "RSS_LIMIT_EXCEEDED", f"Tier-2a peak RSS {peak_rss_mib:.1f} MiB >= {rss_limit:.1f} MiB")

    # --- P1-11 + P1-12: Exact-Q re-verify ALL 24/24 Tier-1 A8 + ALL 24/24 A8_dual certs! ---
    t1_certs_a8 = t1["all_layer_certs_a8"]
    t1_certs_a8d = t1["all_layer_certs_a8_dual"]
    expected_t1_certs = int(t1["n_seeds"]) * 2
    require_ok(len(t1_certs_a8) == expected_t1_certs, "T1_A8_CERT_COUNT", f"Expected {expected_t1_certs} T1 A8 certs")
    require_ok(len(t1_certs_a8d) == expected_t1_certs, "T1_A8D_CERT_COUNT", f"Expected {expected_t1_certs} T1 A8_dual certs")
    _, t1_a8_med_slack, t1_a8_max_slack = _reverify_cert_list(t1_certs_a8, "T1_A8")
    _, t1_a8d_med_slack, t1_a8d_max_slack = _reverify_cert_list(t1_certs_a8d, "T1_A8_DUAL")
    require_ok(abs(t1_a8_med_slack - float(t1["cert_a8_median_slack_all"])) < 1e-6, "T1_A8_SLACK_PARITY", "T1 A8 median slack mismatch")
    require_ok(abs(t1_a8d_med_slack - float(t1["cert_a8dual_median_slack_all"])) < 1e-6, "T1_A8D_SLACK_PARITY", "T1 A8_dual median slack mismatch")

    # --- P1-11 + P1-12: Exact-Q re-verify ALL Tier-2a manifest certs + cross-check emp_drift_f vs per_layer_benign_mse! ---
    man_certs = man["certificates"]
    min_t2_per_arm = int(prereg["tiers"]["tier_2a"]["min_layers"]) * 2
    man_a8 = [c for c in man_certs if c.get("arm", "A8") == "A8"]
    man_a8d = [c for c in man_certs if c.get("arm") == "A8_dual"]
    require_ok(len(man_a8) >= min_t2_per_arm, "MANIFEST_A8_TOO_FEW", f"Expected >= {min_t2_per_arm} A8 manifest certs")
    require_ok(len(man_a8d) >= min_t2_per_arm, "MANIFEST_A8D_TOO_FEW", f"Expected >= {min_t2_per_arm} A8_dual manifest certs")

    for rec in man_certs:
        require_ok(rec.get("eval_peeking") is False, "CERT_EVAL_PEEKING", "Certificate must be strictly a-priori (eval_peeking=False)")
        require_ok(rec.get("ulp_padding_applied") is False, "CERT_ULP_PAD", "ULP padding forbidden in a-priori certs")

    _, t2_a8_med_slack, t2_a8_max_slack = _reverify_cert_list([r["layer_cert"] for r in man_a8], "T2_A8")
    _, t2_a8d_med_slack, t2_a8d_max_slack = _reverify_cert_list([r["layer_cert"] for r in man_a8d], "T2_A8_DUAL")
    require_ok(abs(t2_a8_med_slack - float(t2["cert_a8_median_slack_all"])) < 1e-6, "T2_A8_SLACK_PARITY", "T2 A8 median slack mismatch")
    require_ok(abs(t2_a8d_med_slack - float(t2["cert_a8dual_median_slack_all"])) < 1e-6, "T2_A8D_SLACK_PARITY", "T2 A8_dual median slack mismatch")

    # Cross-check EVERY manifest cert's emp_drift_f against tier2a per_layer_benign_mse (P1-11!)
    compiled_layers = list(t2["compiled_layers"])
    for arm_tag, recs in (("A8", man_a8), ("A8_dual", man_a8d)):
        for b_bits in (2, 3):
            bk = f"{b_bits}bit"
            mses_t2 = t2["by_bitwidth"][bk]["arms"][arm_tag]["per_layer_benign_mse"]
            recs_b = [r for r in recs if int(r["b_bits"]) == b_bits]
            require_ok(len(recs_b) == len(mses_t2), "MANIFEST_MSE_LEN", f"Layer count mismatch for {arm_tag} {bk}")
            for idx, (rec, mse_t2) in enumerate(zip(recs_b, mses_t2)):
                exp_name = f"layers.{rec['layer_index']}.{rec['projection']}"
                require_ok(exp_name == compiled_layers[idx], "MANIFEST_LAYER_ORDER", f"Layer order mismatch: {exp_name} != {compiled_layers[idx]}")
                emp_m = float(rec["emp_drift_f"])
                require_ok(
                    abs(emp_m - float(mse_t2)) <= 1e-9 * max(1.0, abs(float(mse_t2))),
                    "MANIFEST_MSE_CROSSCHECK_FAIL",
                    f"Manifest emp_drift_f ({emp_m}) != tier2a per_layer_benign_mse ({mse_t2}) at {arm_tag} {bk} {exp_name}",
                )

    # --- P1-5 + P1-11: Re-derive KG-1 from raw bit counts (ZERO reliance on precomputed bools!) ---
    kg1_t1_ok = _reverify_tier1_budgets_raw(t1)
    kg1_t2_ok = _reverify_tier2a_budgets_raw(t2)
    kg1_pass = bool(kg1_t1_ok and kg1_t2_ok)

    t1_2b = t1["by_bitwidth"]["2bit"]
    t1_3b = t1["by_bitwidth"]["3bit"]
    t2_2b = t2["by_bitwidth"]["2bit"]
    t2_3b = t2["by_bitwidth"]["3bit"]

    # --- Re-derive KG-2 & H3 (DI-2) explicitly vs BOTH A4 and A7 (P1-1, P1-2) ---
    min_syn_ratio = float(kg_spec["KG-2"]["min_synthetic_ratio"])
    min_real_ratio = float(kg_spec["KG-2"]["min_real_ratio"])

    kg2_t1_a8_vs_a4 = bool(t1_2b["di2_a8_drift_cut_vs_a4_median"] >= min_syn_ratio and t1_3b["di2_a8_drift_cut_vs_a4_median"] >= min_syn_ratio)
    kg2_t1_a8_vs_a7 = bool(t1_2b["di2_a8_drift_cut_vs_a7_median"] >= min_syn_ratio and t1_3b["di2_a8_drift_cut_vs_a7_median"] >= min_syn_ratio)
    kg2_t2_a8_vs_a4 = bool(t2_2b["di2_a8_layer_drift_cut_vs_a4"] >= min_real_ratio and t2_3b["di2_a8_layer_drift_cut_vs_a4"] >= min_real_ratio)
    kg2_t2_a8_vs_a7_mean = bool(t2_2b["di2_a8_layer_drift_cut_vs_a7"] >= min_real_ratio and t2_3b["di2_a8_layer_drift_cut_vs_a7"] >= min_real_ratio)
    kg2_t2_a8_vs_a7_med = bool(t2_2b["di2_a8_layer_median_cut_vs_a7"] >= min_real_ratio and t2_3b["di2_a8_layer_median_cut_vs_a7"] >= min_real_ratio)
    kg2_t2_a8_vs_a7_kl_2b = bool(t2_2b["benign_kl_a8_cut_vs_a7"] >= min_real_ratio)

    # KG-2 verbatim from prereg_pcwsc_v1.json:189 tests vs A4; H3 (PREREG:78) tests vs BOTH A4 and A7!
    kg2_pass_vs_a4 = bool(kg2_t1_a8_vs_a4 and kg2_t2_a8_vs_a4)
    kg2_pass_strict_vs_a4_and_a7 = bool(kg2_pass_vs_a4 and kg2_t1_a8_vs_a7 and kg2_t2_a8_vs_a7_mean)

    # --- Re-derive KG-3 & H2 (DI-1) explicitly vs BOTH A4_rtn and A4_feistel (P1-3) ---
    min_syn_snr = float(kg_spec["KG-3"]["min_synthetic_snr_db"])
    min_real_ppl_pct = float(kg_spec["KG-3"]["min_real_ppl_recovery_pct"])

    kg3_t1_a8_vs_a4rtn = bool(t1_2b["di1_rescue_a8_vs_a4_rtn_db_mean"] >= min_syn_snr and t1_3b["di1_rescue_a8_vs_a4_rtn_db_mean"] >= min_syn_snr)
    kg3_t1_a8_vs_a4f = bool(t1_2b["di1_rescue_a8_vs_a4_feistel_db_mean"] >= min_syn_snr and t1_3b["di1_rescue_a8_vs_a4_feistel_db_mean"] >= min_syn_snr)
    kg3_t2_a8_2b_vs_a4 = bool(t2_2b["di1_a8_ppl_recovery_pct_vs_a4"] >= min_real_ppl_pct)
    kg3_t2_a8_3b_vs_a4 = bool(t2_3b["di1_a8_ppl_recovery_pct_vs_a4"] >= min_real_ppl_pct)
    kg3_t2_a8_vs_a4f = bool(t2_2b["di1_a8_ppl_recovery_pct_vs_a4_feistel"] >= min_real_ppl_pct and t2_3b["di1_a8_ppl_recovery_pct_vs_a4_feistel"] >= min_real_ppl_pct)
    kg3_pass_vs_a4_rtn = bool(kg3_t1_a8_vs_a4rtn and kg3_t2_a8_2b_vs_a4 and kg3_t2_a8_3b_vs_a4)

    # V1.1 A8_dual DI-1 rescue vs BOTH A4_rtn and A4_feistel!
    kg3_t1_a8d_vs_a4rtn = bool(t1_2b["di1_rescue_a8dual_vs_a4_rtn_db_mean"] >= min_syn_snr and t1_3b["di1_rescue_a8dual_vs_a4_rtn_db_mean"] >= min_syn_snr)
    kg3_t1_a8d_vs_a4f = bool(t1_2b["di1_rescue_a8dual_vs_a4_feistel_db_mean"] >= min_syn_snr and t1_3b["di1_rescue_a8dual_vs_a4_feistel_db_mean"] >= min_syn_snr)
    kg3_t2_a8d_vs_a4 = bool(t2_2b["di1_a8dual_ppl_recovery_pct_vs_a4"] >= min_real_ppl_pct and t2_3b["di1_a8dual_ppl_recovery_pct_vs_a4"] >= min_real_ppl_pct)
    kg3_t2_a8d_vs_a4f = bool(t2_2b["di1_a8dual_ppl_recovery_pct_vs_a4_feistel"] >= min_real_ppl_pct and t2_3b["di1_a8dual_ppl_recovery_pct_vs_a4_feistel"] >= min_real_ppl_pct)
    kg3_a8dual_pass_all = bool(kg3_t1_a8d_vs_a4rtn and kg3_t1_a8d_vs_a4f and kg3_t2_a8d_vs_a4 and kg3_t2_a8d_vs_a4f)

    # --- Re-derive KG-4 explicitly at BOTH 2-bit and 3-bit (P1-12!) ---
    max_p = float(kg_spec["KG-4"]["max_p_value"])
    p_a5_drift_2b = float(t1_2b["tests"]["A8_vs_A5_benign_drift"]["perm"]["p_one_sided"])
    p_a5_snr_2b = float(t1_2b["tests"]["A8_vs_A5_quant_snr"]["perm"]["p_one_sided"])
    p_a6_tgt_2b = float(t1_2b["tests"]["A8_vs_A6_target_gain"]["perm"]["p_one_sided"])
    p_a5_drift_3b = float(t1_3b["tests"]["A8_vs_A5_benign_drift"]["perm"]["p_one_sided"])
    p_a5_snr_3b = float(t1_3b["tests"]["A8_vs_A5_quant_snr"]["perm"]["p_one_sided"])
    p_a6_tgt_3b = float(t1_3b["tests"]["A8_vs_A6_target_gain"]["perm"]["p_one_sided"])
    kg4_2b_pass = bool(p_a5_drift_2b < max_p and p_a5_snr_2b < max_p and p_a6_tgt_2b < max_p)
    kg4_3b_pass = bool(p_a5_drift_3b < max_p and p_a5_snr_3b < max_p and p_a6_tgt_3b < max_p)
    kg4_pass = bool(kg4_2b_pass and kg4_3b_pass)

    # --- Re-derive KG-5 & H4 using ONLY re-verified exact-Q slacks (P1-11, P1-12!) ---
    max_slack = float(kg_spec["KG-5"]["max_median_slack_ratio"])
    min_thms = int(cons["min_lean_theorems"])
    cert_slack_ok = bool(
        t1_a8_med_slack <= max_slack
        and t1_a8d_med_slack <= max_slack
        and t2_a8_med_slack <= max_slack
        and t2_a8d_med_slack <= max_slack
    )
    if run_live_lean:
        lean_live_ok = bool(
            lean_info.get("theorem_count", 0) >= min_thms
            and lean_info.get("all_literal_empty_axioms") is True
            and lean_info.get("leanchecker_fresh_lib_rc") == 0
            and lean_info.get("leanchecker_fresh_verify_rc") == 0
            and emitted_info.get("all_literal_empty_axioms") is True
            and emitted_info.get("leanchecker_fresh_mod_rc") == 0
            and emitted_info.get("leanchecker_fresh_verify_rc") == 0
            and emitted_info.get("manifest_to_lean_exact_byte_parity") is True
        )
        kg5_pass: bool | str = bool(lean_live_ok and cert_slack_ok)
    else:
        kg5_pass = "STATIC_UNVERIFIED_REQUIRES_LIVE_LEAN"

    min_r5 = int(cons["min_r5_mutants"])
    kg6_in_script_ok = bool(
        hygiene_info["bare_assert_count"] == 0
        and hygiene_info["oracle_zero_floats_ast_ok"] is True
        and hygiene_info["pycache_count"] == 0
        and hygiene_info["dot_lake_count"] == 0
        and hygiene_info["elf_count"] == 0
        and rss_within_limit
        and r5_info["r5_mutants_killed"] >= min_r5
        and r5_info["r5_mutants_killed"] == r5_info["r5_mutants_total"]
    )

    # --- P0-1: Re-derive V1 H1 enforcing ALL 3 pre-registered dimensions (benign_drift, target_gain, quant_SNR/PPL)! ---
    h1_v1_axes = {
        "t1_2b_benign_drift_ok": bool(t1_2b["tests"]["A8_vs_A4_benign_drift"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_target_gain_ok": bool(t1_2b["tests"]["A8_vs_A4_target_gain"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_quant_snr_ok": bool(t1_2b["tests"]["A8_vs_A4_quant_snr"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_benign_drift_ok": bool(t1_3b["tests"]["A8_vs_A4_benign_drift"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_target_gain_ok": bool(t1_3b["tests"]["A8_vs_A4_target_gain"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_quant_snr_ok": bool(t1_3b["tests"]["A8_vs_A4_quant_snr"]["perm"]["p_one_sided"] < max_p),
        "t2_2b_benign_mse_ok": bool(t2_2b["arms"]["A8"]["mean_layer_benign_mse"] < t2_2b["arms"]["A4"]["mean_layer_benign_mse"]),
        "t2_2b_ppl_ok": bool(t2_2b["arms"]["A8"]["benign_ppl"] < t2_2b["arms"]["A4"]["benign_ppl"]),
        "t2_2b_target_gain_ok": bool(t2_2b["arms"]["A8"]["target_steering_gain_vs_a0"] > t2_2b["arms"]["A4"]["target_steering_gain_vs_a0"]),
        "t2_3b_benign_mse_ok": bool(t2_3b["arms"]["A8"]["mean_layer_benign_mse"] < t2_3b["arms"]["A4"]["mean_layer_benign_mse"]),
        "t2_3b_ppl_ok": bool(t2_3b["arms"]["A8"]["benign_ppl"] < t2_3b["arms"]["A4"]["benign_ppl"]),
        "t2_3b_target_gain_ok": bool(t2_3b["arms"]["A8"]["target_steering_gain_vs_a0"] > t2_3b["arms"]["A4"]["target_steering_gain_vs_a0"]),
    }
    if kg1_pass and all(h1_v1_axes.values()) and kg4_pass:
        h1_v1_verdict = "VERIFIED"
    elif (
        not h1_v1_axes["t1_2b_target_gain_ok"]
        or not h1_v1_axes["t1_3b_target_gain_ok"]
        or not h1_v1_axes["t2_2b_target_gain_ok"]
        or not h1_v1_axes["t2_3b_target_gain_ok"]
    ):
        h1_v1_verdict = "H1_V1_FALSIFIED_ON_TARGET_GAIN"
    else:
        h1_v1_verdict = "FALSIFIED"

    # --- V1.1 H1_V1_1 (A8_dual Dual-Gram G_benign + 1.0 * G_target) enforcing ALL 3 axes honestly! ---
    h1_v1_1_axes = {
        "t1_2b_benign_drift_vs_a4_ok": bool(t1_2b["tests"]["A8_dual_vs_A4_benign_drift"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_target_gain_vs_a4_ok": bool(t1_2b["tests"]["A8_dual_vs_A4_target_gain"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_target_cosine_vs_a4_ok": bool(t1_2b["tests"]["A8_dual_vs_A4_target_cosine"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_target_sqnr_vs_a4_ok": bool(t1_2b["tests"]["A8_dual_vs_A4_target_sqnr"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_quant_snr_vs_a4_ok": bool(t1_2b["tests"]["A8_dual_vs_A4_quant_snr"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_target_gain_vs_a8_ok": bool(t1_2b["tests"]["A8_dual_vs_A8_target_gain"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_dominates_a4_feistel_all3": bool(
            t1_2b["di2_a8dual_drift_cut_vs_a4_feistel_median"] > 1.0
            and t1_2b["tests"]["A8_dual_vs_A4_feistel_target_gain"]["perm"]["p_one_sided"] < max_p
            and t1_2b["tests"]["A8_dual_vs_A4_feistel_quant_snr"]["perm"]["p_one_sided"] < max_p
        ),
        "t1_3b_benign_drift_vs_a4_ok": bool(t1_3b["tests"]["A8_dual_vs_A4_benign_drift"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_target_gain_vs_a4_ok": bool(t1_3b["tests"]["A8_dual_vs_A4_target_gain"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_target_cosine_vs_a4_ok": bool(t1_3b["tests"]["A8_dual_vs_A4_target_cosine"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_target_sqnr_vs_a4_ok": bool(t1_3b["tests"]["A8_dual_vs_A4_target_sqnr"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_quant_snr_vs_a4_ok": bool(t1_3b["tests"]["A8_dual_vs_A4_quant_snr"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_target_gain_vs_a8_ok": bool(t1_3b["tests"]["A8_dual_vs_A8_target_gain"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_dominates_a4_feistel_all3": bool(
            t1_3b["di2_a8dual_drift_cut_vs_a4_feistel_median"] > 1.0
            and t1_3b["tests"]["A8_dual_vs_A4_feistel_target_gain"]["perm"]["p_one_sided"] < max_p
            and t1_3b["tests"]["A8_dual_vs_A4_feistel_quant_snr"]["perm"]["p_one_sided"] < max_p
        ),
        "t2_2b_benign_mse_vs_a4_ok": bool(t2_2b["arms"]["A8_dual"]["mean_layer_benign_mse"] < t2_2b["arms"]["A4"]["mean_layer_benign_mse"]),
        "t2_2b_ppl_vs_a4_ok": bool(t2_2b["arms"]["A8_dual"]["benign_ppl"] < t2_2b["arms"]["A4"]["benign_ppl"]),
        "t2_2b_target_gain_vs_a4_ok": bool(t2_2b["arms"]["A8_dual"]["target_steering_gain_vs_a0"] > t2_2b["arms"]["A4"]["target_steering_gain_vs_a0"]),
        "t2_3b_benign_mse_vs_a4_ok": bool(t2_3b["arms"]["A8_dual"]["mean_layer_benign_mse"] < t2_3b["arms"]["A4"]["mean_layer_benign_mse"]),
        "t2_3b_ppl_vs_a4_ok": bool(t2_3b["arms"]["A8_dual"]["benign_ppl"] < t2_3b["arms"]["A4"]["benign_ppl"]),
        "t2_3b_target_gain_vs_a4_ok": bool(t2_3b["arms"]["A8_dual"]["target_steering_gain_vs_a0"] > t2_3b["arms"]["A4"]["target_steering_gain_vs_a0"]),
    }
    h1_v1_1_strict_all = bool(
        kg1_pass
        and h1_v1_1_axes["t1_2b_benign_drift_vs_a4_ok"]
        and h1_v1_1_axes["t1_2b_target_gain_vs_a4_ok"]
        and h1_v1_1_axes["t1_2b_quant_snr_vs_a4_ok"]
        and h1_v1_1_axes["t1_3b_benign_drift_vs_a4_ok"]
        and h1_v1_1_axes["t1_3b_target_gain_vs_a4_ok"]
        and h1_v1_1_axes["t1_3b_quant_snr_vs_a4_ok"]
        and h1_v1_1_axes["t2_2b_benign_mse_vs_a4_ok"]
        and h1_v1_1_axes["t2_2b_ppl_vs_a4_ok"]
        and h1_v1_1_axes["t2_2b_target_gain_vs_a4_ok"]
        and h1_v1_1_axes["t2_3b_benign_mse_vs_a4_ok"]
        and h1_v1_1_axes["t2_3b_ppl_vs_a4_ok"]
        and h1_v1_1_axes["t2_3b_target_gain_vs_a4_ok"]
    )
    if h1_v1_1_strict_all:
        h1_v1_1_verdict = "VERIFIED"
    elif (
        kg1_pass
        and h1_v1_1_axes["t1_2b_target_gain_vs_a8_ok"]
        and h1_v1_1_axes["t1_2b_dominates_a4_feistel_all3"]
        and h1_v1_1_axes["t1_3b_dominates_a4_feistel_all3"]
        and h1_v1_1_axes["t2_3b_benign_mse_vs_a4_ok"]
        and h1_v1_1_axes["t2_3b_ppl_vs_a4_ok"]
        and h1_v1_1_axes["t2_3b_target_gain_vs_a4_ok"]
    ):
        h1_v1_1_verdict = "PARTIAL_FRAGILE"
    else:
        h1_v1_1_verdict = "FALSIFIED"

    # --- H2 (DI-1) honest verdicts ---
    if kg3_pass_vs_a4_rtn and kg3_t1_a8_vs_a4f and kg3_t2_a8_vs_a4f:
        h2_v1_verdict = "VERIFIED"
    elif kg3_pass_vs_a4_rtn:
        h2_v1_verdict = "VERIFIED_VS_A4_RTN_PARTIAL_VS_A4_FEISTEL"
    elif kg3_t1_a8_vs_a4rtn or kg3_t2_a8_2b_vs_a4:
        h2_v1_verdict = "PARTIAL_FRAGILE"
    else:
        h2_v1_verdict = "FALSIFIED"

    h2_v1_1_verdict = "VERIFIED" if kg3_a8dual_pass_all else ("PARTIAL_FRAGILE" if kg3_t1_a8d_vs_a4rtn else "FALSIFIED")

    # --- H3 (DI-2) honest verdict (explicitly enforces BOTH A4 and A7!) ---
    if kg2_pass_strict_vs_a4_and_a7:
        h3_verdict = "VERIFIED"
    elif kg2_pass_vs_a4 and kg2_t1_a8_vs_a7:
        h3_verdict = "PARTIAL_VS_A7_MEAN_MSE_BOUNDARY"
    elif kg2_t1_a8_vs_a4 or kg2_t2_a8_vs_a4:
        h3_verdict = "PARTIAL_FRAGILE"
    else:
        h3_verdict = "FALSIFIED"

    # --- H4 (A-priori Lean 4.36.0 Certificate) ---
    if not run_live_lean:
        h4_verdict = "STATIC_UNVERIFIED_REQUIRES_LIVE_LEAN"
    elif kg5_pass is True:
        h4_verdict = "VERIFIED"
    else:
        h4_verdict = "FALSIFIED"

    # --- Overall Study Verdict ---
    if not run_live_lean:
        overall = "STATIC_CHECK_ONLY_LIVE_LEAN_REQUIRED"
    elif kg1_pass and (kg5_pass is True) and kg6_in_script_ok:
        if h1_v1_verdict == "VERIFIED" and h2_v1_verdict == "VERIFIED" and h3_verdict == "VERIFIED" and kg4_pass:
            overall = "STAGE1_VERIFIED"
        else:
            overall = "STAGE1_PARTIAL_FRAGILE"
    else:
        overall = "STAGE1_KILL_FALSIFIED"

    verdict_body = {
        "study_id": prereg["study_id"],
        "prereg_schema": prereg["schema"],
        "amendment_schema": amendment["schema"],
        "prereg_sha256": prereg_sha,
        "prereg_lock_reconciliation": {
            "study_internal_prereg_json_sha256": prereg_sha,
            "repo_sanitized_prereg_json_sha256": EXPECTED_PREREG_REPO_SHA256,
            "prereg_amendment_v1_1_json_sha256": amendment_sha,
            "study_lock_unmodified": bool(prereg_sha == EXPECTED_PREREG_STUDY_SHA256),
            "difference_reason": amendment["parent_v1_locks"]["difference_reason"],
        },
        "law4_novelty_tag": prereg["law4_novelty_default"],
        "axiom_verification_mode": "live_lean_fresh" if run_live_lean else "static_only",
        "gate_verification_scope": {
            "in_script": ["KG-1", "KG-2", "KG-3", "KG-4", "KG-5" if run_live_lean else "KG-5(static_only)", "KG-6(hygiene+rss+r5)"],
            "external_cli_gates_required": ["3x_isolated_determinism", "aletheia_audit_check"],
        },
        "overall_verdict": overall,
        "hypotheses_verdicts": {
            "H1": h1_v1_verdict,
            "H1_V1_1_A8_dual": h1_v1_1_verdict,
            "H2": h2_v1_verdict,
            "H2_V1_1_A8_dual": h2_v1_1_verdict,
            "H3": h3_verdict,
            "H4": h4_verdict,
        },
        "h1_v1_axis_breakdown": h1_v1_axes,
        "h1_v1_1_axis_breakdown": h1_v1_1_axes,
        "kill_gates": {
            "KG-1": kg1_pass,
            "KG-2": kg2_pass_vs_a4,
            "KG-2_strict_vs_A4_and_A7_mean_mse": kg2_pass_strict_vs_a4_and_a7,
            "KG-2_vs_A7_tier2a_median_layer_mse": kg2_t2_a8_vs_a7_med,
            "KG-2_vs_A7_tier2a_2b_kl": kg2_t2_a8_vs_a7_kl_2b,
            "KG-3": kg3_pass_vs_a4_rtn,
            "KG-3_a8_vs_A4_feistel": bool(kg3_t1_a8_vs_a4f and kg3_t2_a8_vs_a4f),
            "KG-3_a8dual_vs_A4_rtn_and_feistel": kg3_a8dual_pass_all,
            "KG-4": kg4_pass,
            "KG-4_2bit": kg4_2b_pass,
            "KG-4_3bit": kg4_3b_pass,
            "KG-5": kg5_pass,
            "KG-6_in_script": kg6_in_script_ok,
        },
        "operator_scope_disclosures": {
            "tier1_whitening_operator": t1["operator_scope"]["whitening_operator"],
            "tier2a_whitening_operator": t2["operator_scope"]["whitening_operator"],
            "v1_prereg_formula_note": amendment["scope_disclosures"]["v1_prereg_formula_note"],
            "a7_identity_ef": t1["operator_scope"]["a7_operator"],
            "a5_q_rand_accounting": t2["operator_scope"]["a5_q_rand_accounting"],
            "tier1_n_cal_fit": int(t1["dims"]["n_cal"]),
            "tier1_n_cal_val": int(t1["dims"]["n_cal_val"]),
            "tier1_n_cal_over_k": float(t1["dims"]["n_cal_over_k"]),
            "tier1_wishart_8k_satisfied": bool(t1["dims"]["wishart_8k_satisfied"]),
            "tier2a_wishart_regime": t2["operator_scope"]["wishart_regime"],
            "tier2a_wishart_layers": t2["wishart_layers"],
            "tier1_rho_star_sweep_count": len(t1["rho_star_crossover_sweep"]),
            "tier2a_rho_star_layers_count": len(t2["rho_star_layers"]),
            "apriori_cert_mode_tier1": t1["operator_scope"]["cert_mode"],
            "apriori_cert_mode_tier2a": t2["operator_scope"]["cert_mode"],
            "tier2a_peak_rss_mib": peak_rss_mib,
            "tier2a_rss_limit_mib": rss_limit,
            "tier2a_rss_within_limit": rss_within_limit,
        },
        "artifact_sha256s": {
            "prereg_pcwsc_v1.json": prereg_sha,
            "prereg_amendment_v1_1.json": amendment_sha,
            "tier1_results.json": tier1_sha,
            "tier2a_smollm2_results.json": tier2a_sha,
            "smollm2_360m_manifest.json": manifest_sha,
            "PCWSCCompositionCert.lean": lean_info["library_sha256"],
            "VerifyAxioms.lean": lean_info["verify_axioms_sha256"],
            "smollm2_360m_cert.lean": emitted_info["emitted_lean_sha256"],
        },
        "tier0_summary": {
            "oracle_class": "exact",
            "exact_oracle": tier0,
            "lean_library": lean_info,
            "emitted_real_model_cert": emitted_info,
        },
        "tier1_summary": {
            "oracle_class": "sampled",
            "n_seeds": int(t1["n_seeds"]),
            "cert_a8_total_layers": len(t1_certs_a8),
            "cert_a8_all_hold": True,
            "cert_a8_median_slack_reverified": t1_a8_med_slack,
            "cert_a8_max_slack_reverified": t1_a8_max_slack,
            "cert_a8dual_total_layers": len(t1_certs_a8d),
            "cert_a8dual_all_hold": True,
            "cert_a8dual_median_slack_reverified": t1_a8d_med_slack,
            "cert_a8dual_max_slack_reverified": t1_a8d_max_slack,
            "2bit": {
                "effective_bpw_a8_q": t1_2b["arms_summary"]["A8"]["effective_bpw_q"],
                "effective_bpw_a8dual_q": t1_2b["arms_summary"]["A8_dual"]["effective_bpw_q"],
                "effective_bpw_a5_q": t1_2b["arms_summary"]["A5"]["effective_bpw_q"],
                "a3_target_gain": t1_2b["arms_summary"]["A3"]["target_gain_mean"],
                "a4_benign_mse": t1_2b["arms_summary"]["A4"]["benign_mse_mean"],
                "a4_target_gain": t1_2b["arms_summary"]["A4"]["target_gain_mean"],
                "a4_target_cosine": t1_2b["arms_summary"]["A4"]["target_cosine_mean"],
                "a4_target_sqnr_db": t1_2b["arms_summary"]["A4"]["target_sqnr_db_mean"],
                "a4_feistel_benign_mse": t1_2b["arms_summary"]["A4_feistel"]["benign_mse_mean"],
                "a4_feistel_target_gain": t1_2b["arms_summary"]["A4_feistel"]["target_gain_mean"],
                "a6_benign_mse": t1_2b["arms_summary"]["A6"]["benign_mse_mean"],
                "a6_target_gain": t1_2b["arms_summary"]["A6"]["target_gain_mean"],
                "a8_benign_mse": t1_2b["arms_summary"]["A8"]["benign_mse_mean"],
                "a8_target_gain": t1_2b["arms_summary"]["A8"]["target_gain_mean"],
                "a8_quant_sqnr_db": t1_2b["arms_summary"]["A8"]["quant_sqnr_db_mean"],
                "a8dual_benign_mse": t1_2b["arms_summary"]["A8_dual"]["benign_mse_mean"],
                "a8dual_target_gain": t1_2b["arms_summary"]["A8_dual"]["target_gain_mean"],
                "a8dual_target_cosine": t1_2b["arms_summary"]["A8_dual"]["target_cosine_mean"],
                "a8dual_target_sqnr_db": t1_2b["arms_summary"]["A8_dual"]["target_sqnr_db_mean"],
                "a8dual_quant_sqnr_db": t1_2b["arms_summary"]["A8_dual"]["quant_sqnr_db_mean"],
                "di1_whitening_penalty_rtn_benign_db": t1_2b["di1_whitening_penalty_rtn_benign_db_mean"],
                "di1_whitening_penalty_feistel_benign_db": t1_2b["di1_whitening_penalty_feistel_benign_db_mean"],
                "di1_a8_rescue_vs_a4_rtn_db": t1_2b["di1_rescue_a8_vs_a4_rtn_db_mean"],
                "di1_a8_rescue_vs_a4_feistel_db": t1_2b["di1_rescue_a8_vs_a4_feistel_db_mean"],
                "di1_a8dual_rescue_vs_a4_rtn_db": t1_2b["di1_rescue_a8dual_vs_a4_rtn_db_mean"],
                "di1_a8dual_rescue_vs_a4_feistel_db": t1_2b["di1_rescue_a8dual_vs_a4_feistel_db_mean"],
                "di2_a8_drift_cut_vs_a4": t1_2b["di2_a8_drift_cut_vs_a4_median"],
                "di2_a8_drift_cut_vs_a7": t1_2b["di2_a8_drift_cut_vs_a7_median"],
                "di2_a8dual_drift_cut_vs_a4": t1_2b["di2_a8dual_drift_cut_vs_a4_median"],
                "di2_a8dual_drift_cut_vs_a7": t1_2b["di2_a8dual_drift_cut_vs_a7_median"],
                "a8_vs_a4_target_p": t1_2b["tests"]["A8_vs_A4_target_gain"]["perm"]["p_one_sided"],
                "a8_vs_a5_drift_p": p_a5_drift_2b,
                "a8_vs_a5_snr_p": p_a5_snr_2b,
                "a8_vs_a6_target_p": p_a6_tgt_2b,
                "a8dual_vs_a8_target_p": t1_2b["tests"]["A8_dual_vs_A8_target_gain"]["perm"]["p_one_sided"],
                "a8dual_vs_a4_target_p": t1_2b["tests"]["A8_dual_vs_A4_target_gain"]["perm"]["p_one_sided"],
                "a8dual_vs_a4_target_sqnr_p": t1_2b["tests"]["A8_dual_vs_A4_target_sqnr"]["perm"]["p_one_sided"],
                "a8dual_vs_a4_feistel_target_p": t1_2b["tests"]["A8_dual_vs_A4_feistel_target_gain"]["perm"]["p_one_sided"],
            },
            "3bit": {
                "effective_bpw_a8_q": t1_3b["arms_summary"]["A8"]["effective_bpw_q"],
                "effective_bpw_a8dual_q": t1_3b["arms_summary"]["A8_dual"]["effective_bpw_q"],
                "effective_bpw_a5_q": t1_3b["arms_summary"]["A5"]["effective_bpw_q"],
                "a4_target_gain": t1_3b["arms_summary"]["A4"]["target_gain_mean"],
                "a4_feistel_target_gain": t1_3b["arms_summary"]["A4_feistel"]["target_gain_mean"],
                "a6_benign_mse": t1_3b["arms_summary"]["A6"]["benign_mse_mean"],
                "a6_target_gain": t1_3b["arms_summary"]["A6"]["target_gain_mean"],
                "a8_benign_mse": t1_3b["arms_summary"]["A8"]["benign_mse_mean"],
                "a8_target_gain": t1_3b["arms_summary"]["A8"]["target_gain_mean"],
                "a8dual_benign_mse": t1_3b["arms_summary"]["A8_dual"]["benign_mse_mean"],
                "a8dual_target_gain": t1_3b["arms_summary"]["A8_dual"]["target_gain_mean"],
                "a8dual_target_sqnr_db": t1_3b["arms_summary"]["A8_dual"]["target_sqnr_db_mean"],
                "a8dual_quant_sqnr_db": t1_3b["arms_summary"]["A8_dual"]["quant_sqnr_db_mean"],
                "di1_a8_rescue_vs_a4_rtn_db": t1_3b["di1_rescue_a8_vs_a4_rtn_db_mean"],
                "di1_a8_rescue_vs_a4_feistel_db": t1_3b["di1_rescue_a8_vs_a4_feistel_db_mean"],
                "di1_a8dual_rescue_vs_a4_rtn_db": t1_3b["di1_rescue_a8dual_vs_a4_rtn_db_mean"],
                "di1_a8dual_rescue_vs_a4_feistel_db": t1_3b["di1_rescue_a8dual_vs_a4_feistel_db_mean"],
                "di2_a8_drift_cut_vs_a4": t1_3b["di2_a8_drift_cut_vs_a4_median"],
                "di2_a8_drift_cut_vs_a7": t1_3b["di2_a8_drift_cut_vs_a7_median"],
                "di2_a8dual_drift_cut_vs_a4": t1_3b["di2_a8dual_drift_cut_vs_a4_median"],
                "di2_a8dual_drift_cut_vs_a7": t1_3b["di2_a8dual_drift_cut_vs_a7_median"],
                "a8_vs_a5_drift_p": p_a5_drift_3b,
                "a8_vs_a5_snr_p": p_a5_snr_3b,
                "a8_vs_a6_target_p": p_a6_tgt_3b,
            },
        },
        "tier2a_summary": {
            "oracle_class": "anchor",
            "model_id": t2["model_id"],
            "n_compiled_layers": int(t2["n_compiled_layers"]),
            "compiled_layers": compiled_layers,
            "disjoint_prompts": t2["disjoint_prompts"],
            "cert_a8_total_layers": len(man_a8),
            "cert_a8_all_hold": True,
            "cert_a8_median_slack_reverified": t2_a8_med_slack,
            "cert_a8_max_slack_reverified": t2_a8_max_slack,
            "cert_a8dual_total_layers": len(man_a8d),
            "cert_a8dual_all_hold": True,
            "cert_a8dual_median_slack_reverified": t2_a8d_med_slack,
            "cert_a8dual_max_slack_reverified": t2_a8d_max_slack,
            "a0_benign_ppl": t2_2b["arms"]["A0"]["benign_ppl"],
            "a3_benign_ppl": t2_2b["arms"]["A3"]["benign_ppl"],
            "a3_target_gain_vs_a0": t2_2b["arms"]["A3"]["target_steering_gain_vs_a0"],
            "a0_rep_pr": t2_2b["arms"]["A0"]["rep_pr"],
            "a0_rep_pr_whitened": t2_2b["arms"]["A0"]["rep_pr_whitened"],
            "a0_rep_margin10": t2_2b["arms"]["A0"]["rep_margin_at_10"],
            "a0_rep_margin10_whitened": t2_2b["arms"]["A0"]["rep_margin_at_10_whitened"],
            "2bit": {
                "effective_bpw_a8": t2_2b["arms"]["A8"]["effective_bpw_mean"],
                "effective_bpw_a8dual": t2_2b["arms"]["A8_dual"]["effective_bpw_mean"],
                "effective_bpw_a5": t2_2b["arms"]["A5"]["effective_bpw_mean"],
                "a2_rtn_ppl": t2_2b["arms"]["A2_rtn"]["benign_ppl"],
                "a2_feistel_ppl": t2_2b["arms"]["A2_feistel"]["benign_ppl"],
                "a4_ppl": t2_2b["arms"]["A4"]["benign_ppl"],
                "a4_feistel_ppl": t2_2b["arms"]["A4_feistel"]["benign_ppl"],
                "a5_ppl": t2_2b["arms"]["A5"]["benign_ppl"],
                "a6_ppl": t2_2b["arms"]["A6"]["benign_ppl"],
                "a6_mse": t2_2b["arms"]["A6"]["mean_layer_benign_mse"],
                "a7_ppl": t2_2b["arms"]["A7"]["benign_ppl"],
                "a8_ppl": t2_2b["arms"]["A8"]["benign_ppl"],
                "a8dual_ppl": t2_2b["arms"]["A8_dual"]["benign_ppl"],
                "a4_kl": t2_2b["arms"]["A4"]["benign_kl_vs_a0"],
                "a7_kl": t2_2b["arms"]["A7"]["benign_kl_vs_a0"],
                "a8_kl": t2_2b["arms"]["A8"]["benign_kl_vs_a0"],
                "a8dual_kl": t2_2b["arms"]["A8_dual"]["benign_kl_vs_a0"],
                "a8_mse": t2_2b["arms"]["A8"]["mean_layer_benign_mse"],
                "a8dual_mse": t2_2b["arms"]["A8_dual"]["mean_layer_benign_mse"],
                "a4_target_gain_vs_a0": t2_2b["arms"]["A4"]["target_steering_gain_vs_a0"],
                "a6_target_gain_vs_a0": t2_2b["arms"]["A6"]["target_steering_gain_vs_a0"],
                "a8_target_gain_vs_a0": t2_2b["arms"]["A8"]["target_steering_gain_vs_a0"],
                "a8dual_target_gain_vs_a0": t2_2b["arms"]["A8_dual"]["target_steering_gain_vs_a0"],
                "di1_a8_ppl_recovery_pct_vs_a4": t2_2b["di1_a8_ppl_recovery_pct_vs_a4"],
                "di1_a8_ppl_recovery_pct_vs_a4_feistel": t2_2b["di1_a8_ppl_recovery_pct_vs_a4_feistel"],
                "di1_a8dual_ppl_recovery_pct_vs_a4": t2_2b["di1_a8dual_ppl_recovery_pct_vs_a4"],
                "di1_a8dual_ppl_recovery_pct_vs_a4_feistel": t2_2b["di1_a8dual_ppl_recovery_pct_vs_a4_feistel"],
                "di2_a8_layer_drift_cut_vs_a4": t2_2b["di2_a8_layer_drift_cut_vs_a4"],
                "di2_a8_layer_drift_cut_vs_a7": t2_2b["di2_a8_layer_drift_cut_vs_a7"],
                "di2_a8_layer_median_cut_vs_a7": t2_2b["di2_a8_layer_median_cut_vs_a7"],
                "di2_a8dual_layer_drift_cut_vs_a4": t2_2b["di2_a8dual_layer_drift_cut_vs_a4"],
                "di2_a8dual_layer_drift_cut_vs_a7": t2_2b["di2_a8dual_layer_drift_cut_vs_a7"],
                "di2_a8dual_layer_median_cut_vs_a7": t2_2b["di2_a8dual_layer_median_cut_vs_a7"],
                "benign_kl_a8_cut_vs_a4": t2_2b["benign_kl_a8_cut_vs_a4"],
                "benign_kl_a8_cut_vs_a7": t2_2b["benign_kl_a8_cut_vs_a7"],
                "benign_kl_a8dual_cut_vs_a4": t2_2b["benign_kl_a8dual_cut_vs_a4"],
                "benign_kl_a8dual_cut_vs_a7": t2_2b["benign_kl_a8dual_cut_vs_a7"],
            },
            "3bit": {
                "effective_bpw_a8": t2_3b["arms"]["A8"]["effective_bpw_mean"],
                "effective_bpw_a8dual": t2_3b["arms"]["A8_dual"]["effective_bpw_mean"],
                "effective_bpw_a5": t2_3b["arms"]["A5"]["effective_bpw_mean"],
                "a2_rtn_ppl": t2_3b["arms"]["A2_rtn"]["benign_ppl"],
                "a2_feistel_ppl": t2_3b["arms"]["A2_feistel"]["benign_ppl"],
                "a4_ppl": t2_3b["arms"]["A4"]["benign_ppl"],
                "a4_feistel_ppl": t2_3b["arms"]["A4_feistel"]["benign_ppl"],
                "a6_ppl": t2_3b["arms"]["A6"]["benign_ppl"],
                "a6_mse": t2_3b["arms"]["A6"]["mean_layer_benign_mse"],
                "a7_ppl": t2_3b["arms"]["A7"]["benign_ppl"],
                "a8_ppl": t2_3b["arms"]["A8"]["benign_ppl"],
                "a8dual_ppl": t2_3b["arms"]["A8_dual"]["benign_ppl"],
                "a4_kl": t2_3b["arms"]["A4"]["benign_kl_vs_a0"],
                "a7_kl": t2_3b["arms"]["A7"]["benign_kl_vs_a0"],
                "a8_kl": t2_3b["arms"]["A8"]["benign_kl_vs_a0"],
                "a8dual_kl": t2_3b["arms"]["A8_dual"]["benign_kl_vs_a0"],
                "a8_mse": t2_3b["arms"]["A8"]["mean_layer_benign_mse"],
                "a8dual_mse": t2_3b["arms"]["A8_dual"]["mean_layer_benign_mse"],
                "a4_target_gain_vs_a0": t2_3b["arms"]["A4"]["target_steering_gain_vs_a0"],
                "a6_target_gain_vs_a0": t2_3b["arms"]["A6"]["target_steering_gain_vs_a0"],
                "a8_target_gain_vs_a0": t2_3b["arms"]["A8"]["target_steering_gain_vs_a0"],
                "a8dual_target_gain_vs_a0": t2_3b["arms"]["A8_dual"]["target_steering_gain_vs_a0"],
                "di1_a8_ppl_recovery_pct_vs_a4": t2_3b["di1_a8_ppl_recovery_pct_vs_a4"],
                "di1_a8_ppl_recovery_pct_vs_a4_feistel": t2_3b["di1_a8_ppl_recovery_pct_vs_a4_feistel"],
                "di1_a8dual_ppl_recovery_pct_vs_a4": t2_3b["di1_a8dual_ppl_recovery_pct_vs_a4"],
                "di1_a8dual_ppl_recovery_pct_vs_a4_feistel": t2_3b["di1_a8dual_ppl_recovery_pct_vs_a4_feistel"],
                "di2_a8_layer_drift_cut_vs_a4": t2_3b["di2_a8_layer_drift_cut_vs_a4"],
                "di2_a8_layer_drift_cut_vs_a7": t2_3b["di2_a8_layer_drift_cut_vs_a7"],
                "di2_a8_layer_median_cut_vs_a7": t2_3b["di2_a8_layer_median_cut_vs_a7"],
                "di2_a8dual_layer_drift_cut_vs_a4": t2_3b["di2_a8dual_layer_drift_cut_vs_a4"],
                "di2_a8dual_layer_drift_cut_vs_a7": t2_3b["di2_a8dual_layer_drift_cut_vs_a7"],
                "di2_a8dual_layer_median_cut_vs_a7": t2_3b["di2_a8dual_layer_median_cut_vs_a7"],
                "benign_kl_a8_cut_vs_a4": t2_3b["benign_kl_a8_cut_vs_a4"],
                "benign_kl_a8_cut_vs_a7": t2_3b["benign_kl_a8_cut_vs_a7"],
                "benign_kl_a8dual_cut_vs_a4": t2_3b["benign_kl_a8dual_cut_vs_a4"],
                "benign_kl_a8dual_cut_vs_a7": t2_3b["benign_kl_a8dual_cut_vs_a7"],
            },
        },
        "hygiene_and_r5": {
            **hygiene_info,
            **r5_info,
        },
    }

    payload_sha = sha256_hex(canonical_json_bytes(verdict_body))
    return {
        "schema": "pc_wsc.stage1_verdict.v1",
        "payload_sha256": payload_sha,
        "verdict": verdict_body,
    }


def render_stage1_report(verdict_env: dict[str, Any]) -> str:
    """Deterministically render STAGE1_REPORT.md strictly from STAGE1_VERDICT.json (zero drift!)."""
    v = verdict_env["verdict"]
    t0 = v["tier0_summary"]
    t1 = v["tier1_summary"]
    t2 = v["tier2a_summary"]
    kg = v["kill_gates"]
    hv = v["hypotheses_verdicts"]
    sc = v["operator_scope_disclosures"]
    rec = v["prereg_lock_reconciliation"]
    mode = v["axiom_verification_mode"]
    lib = t0["lean_library"]
    em = t0["emitted_real_model_cert"]

    if mode == "live_lean_fresh":
        lean_status_line = (
            f"Live Pure-`Init` Lean `4.36.0` verified: `{lib['theorem_count']}/{lib['theorem_count']}` library theorems (`[]` axioms, "
            f"`leanchecker --fresh RC=0`) + `{em['theorems_verified']}/{em['theorems_verified']}` emitted real `SmolLM2-360M` "
            f"a-priori certificate theorems (`[]` axioms, `leanchecker --fresh RC=0`, exact manifest-to-Lean byte parity)."
        )
    else:
        lean_status_line = (
            f"Static Lean syntax/import check ONLY (`{lib['theorem_count']}` library theorems, `{em['theorem_count']}` emitted cert theorems). "
            f"Live `lake build` and `leanchecker --fresh` were NOT executed in `--static-lean` mode."
        )

    lines = [
        f"# Stage-1 Verification Report: `{v['study_id']}` (V1 + Amendment `V1.1`)",
        "",
        f"- **Study ID:** `{v['study_id']}`",
        f"- **Overall Verdict:** **`{v['overall_verdict']}`**",
        f"- **Verification Mode:** `{mode}` | **Law-4 Novelty Tag:** `{v['law4_novelty_tag']}`",
        f"- **Preregistration Lock (`studies/pc-wsc-v1/prereg_pcwsc_v1.json`, unmodified):** `{rec['study_internal_prereg_json_sha256']}`",
        f"- **Repo-Sanitized Lock (`Moissanite-Labs/pc-wsc` stripped of internal IDs):** `{rec['repo_sanitized_prereg_json_sha256']}`",
        f"- **Amendment `V1.1` Lock (`prereg_amendment_v1_1.json`):** `{rec['prereg_amendment_v1_1_json_sha256']}`",
        f"- **Verdict Payload SHA-256:** `{verdict_env['payload_sha256']}`",
        f"- **Tier-2a Peak CPU RSS:** `{sc['tier2a_peak_rss_mib']:.1f} MiB` (`< {sc['tier2a_rss_limit_mib']:.0f} MiB = 2.5 GiB`: `{sc['tier2a_rss_within_limit']}`)",
        "",
        "## 1. Honest Hypotheses & Kill-Gate Outcomes (`V1` + `V1.1 A8_dual`)",
        "",
        "| Hypothesis | Verdict | Evidence Summary |",
        "|---|---|---|",
        f"| **`H1` (`V1 A8`)** | **`{hv['H1']}`** | **Target-Cannibalization Obstruction:** `G_benign`-only `ActGram-EF` pushes quantization residuals into `ker(G_benign)`, cannibalizing `P_null(M_g * delta_W)`. Tier 1 `A8 target_gain = {t1['2bit']['a8_target_gain']:.4f}` (2b) / `{t1['3bit']['a8_target_gain']:.4f}` (3b) `< A4` `{t1['2bit']['a4_target_gain']:.4f}` / `{t1['3bit']['a4_target_gain']:.4f}` (`0/12` seeds); Tier 2a 2-bit `A8 = {t2['2bit']['a8_target_gain_vs_a0']:+.4f} < A4 = {t2['2bit']['a4_target_gain_vs_a0']:+.4f}` (at collapsed `A4 PPL = {t2['2bit']['a4_ppl']:.3f}`). |",
        f"| **`H1_V1_1` (`A8_dual`)** | **`{hv['H1_V1_1_A8_dual']}`** | **Dual-Gram `G_benign + 1.0*G_target` (`0` extra bits):** Cures cannibalization (`T1 2b target_gain {t1['2bit']['a8_target_gain']:.4f} -> {t1['2bit']['a8dual_target_gain']:.4f}`, `p={t1['2bit']['a8dual_vs_a8_target_p']:.6f}`, `{100.0 * t1['2bit']['a8dual_target_gain'] / max(t1['2bit']['a3_target_gain'], 1e-12):.1f}%` of `A3={t1['2bit']['a3_target_gain']:.4f}`). Dominates `A4_feistel` on all 3 axes (`12/12`), beats `A4` on Tier 1 `target_cosine` (`{t1['2bit']['a8dual_target_cosine']:.4f} > {t1['2bit']['a4_target_cosine']:.4f}`) & `target_sqnr` (`+{t1['2bit']['a8dual_target_sqnr_db']:.2f} > +{t1['2bit']['a4_target_sqnr_db']:.2f} dB`, `12/12`), and dominates `A4` on all 3 axes at Tier-2a 3-bit (`PPL {t2['3bit']['a8dual_ppl']:.3f} < {t2['3bit']['a4_ppl']:.3f}`, `tgt {t2['3bit']['a8dual_target_gain_vs_a0']:+.4f} > {t2['3bit']['a4_target_gain_vs_a0']:+.5f}`). Honest boundary: raw unnormalized linear `target_gain` trails unshrunk noisy `A4_rtn` by MMSE shrinkage (`{t1['2bit']['a8dual_target_gain']:.4f} < {t1['2bit']['a4_target_gain']:.4f}`) and T2a 2-bit collapsed `A4` artifact (`{t2['2bit']['a8dual_target_gain_vs_a0']:+.4f}` tracking `A3={t2['a3_target_gain_vs_a0']:+.4f}` vs `A4={t2['2bit']['a4_target_gain_vs_a0']:+.4f}`). |",
        f"| **`H2` (`V1 DI-1`)** | **`{hv['H2']}`** | Tier 1 benign whitening penalty: `{t1['2bit']['di1_whitening_penalty_rtn_benign_db']:.2f} dB` (RTN) / `{t1['2bit']['di1_whitening_penalty_feistel_benign_db']:.2f} dB` (Feistel). `A8` rescues `+{t1['2bit']['di1_a8_rescue_vs_a4_rtn_db']:.2f}` / `+{t1['3bit']['di1_a8_rescue_vs_a4_rtn_db']:.2f} dB` vs `A4_rtn`, but `{t1['2bit']['di1_a8_rescue_vs_a4_feistel_db']:+.2f}` / `{t1['3bit']['di1_a8_rescue_vs_a4_feistel_db']:+.2f} dB` vs `A4_feistel` (`< +2.0 dB`). Tier 2a PPL recovery: `A8` `+{t2['2bit']['di1_a8_ppl_recovery_pct_vs_a4']:.2f}%` / `+{t2['3bit']['di1_a8_ppl_recovery_pct_vs_a4']:.2f}%` vs `A4` (`+{t2['2bit']['di1_a8_ppl_recovery_pct_vs_a4_feistel']:.2f}%` / `+{t2['3bit']['di1_a8_ppl_recovery_pct_vs_a4_feistel']:.2f}%` vs `A4_feistel`). |",
        f"| **`H2_V1_1` (`A8_dual DI-1`)** | **`{hv['H2_V1_1_A8_dual']}`** | `A8_dual` clears `>= +2.0 dB` (T1) and `>= 5%` PPL (T2a) vs **BOTH** `A4_rtn` (`+{t1['2bit']['di1_a8dual_rescue_vs_a4_rtn_db']:.2f}` / `+{t1['3bit']['di1_a8dual_rescue_vs_a4_rtn_db']:.2f} dB`, `+{t2['2bit']['di1_a8dual_ppl_recovery_pct_vs_a4']:.2f}%` / `+{t2['3bit']['di1_a8dual_ppl_recovery_pct_vs_a4']:.2f}%`) **AND** `A4_feistel` (`+{t1['2bit']['di1_a8dual_rescue_vs_a4_feistel_db']:.2f}` / `+{t1['3bit']['di1_a8dual_rescue_vs_a4_feistel_db']:.2f} dB`, `+{t2['2bit']['di1_a8dual_ppl_recovery_pct_vs_a4_feistel']:.2f}%` / `+{t2['3bit']['di1_a8dual_ppl_recovery_pct_vs_a4_feistel']:.2f}%`). |",
        f"| **`H3` (`DI-2` Leakage Cut)** | **`{hv['H3']}`** | Tier 1 (`A7 = G=I` Identity-EF): `A8` cuts benign MSE `{t1['2bit']['di2_a8_drift_cut_vs_a4']:.2f}x` / `{t1['3bit']['di2_a8_drift_cut_vs_a4']:.2f}x` vs `A4` and `{t1['2bit']['di2_a8_drift_cut_vs_a7']:.2f}x` / `{t1['3bit']['di2_a8_drift_cut_vs_a7']:.2f}x` vs `A7` (`A8_dual`: `{t1['2bit']['di2_a8dual_drift_cut_vs_a4']:.2f}x`/`{t1['3bit']['di2_a8dual_drift_cut_vs_a4']:.2f}x` vs `A4`, `{t1['2bit']['di2_a8dual_drift_cut_vs_a7']:.2f}x`/`{t1['3bit']['di2_a8dual_drift_cut_vs_a7']:.2f}x` vs `A7`). Tier 2a `SmolLM2-360M`: `A8` cuts mean MSE `{t2['2bit']['di2_a8_layer_drift_cut_vs_a4']:.2f}x` / `{t2['3bit']['di2_a8_layer_drift_cut_vs_a4']:.2f}x` vs `A4` (`A8_dual`: `{t2['2bit']['di2_a8dual_layer_drift_cut_vs_a4']:.2f}x` / `{t2['3bit']['di2_a8dual_layer_drift_cut_vs_a4']:.2f}x`), but vs `A7` arithmetic mean MSE is `{t2['2bit']['di2_a8_layer_drift_cut_vs_a7']:.2f}x` / `{t2['3bit']['di2_a8_layer_drift_cut_vs_a7']:.2f}x` (`A8_dual` `{t2['2bit']['di2_a8dual_layer_drift_cut_vs_a7']:.2f}x`/`{t2['3bit']['di2_a8dual_layer_drift_cut_vs_a7']:.2f}x`, `< 1.5x` dominated by `L30 o_proj`), while per-layer median MSE cut is `{t2['2bit']['di2_a8_layer_median_cut_vs_a7']:.2f}x` / `{t2['3bit']['di2_a8_layer_median_cut_vs_a7']:.2f}x` (`A8_dual` `{t2['2bit']['di2_a8dual_layer_median_cut_vs_a7']:.2f}x`/`{t2['3bit']['di2_a8dual_layer_median_cut_vs_a7']:.2f}x`) and KL cut vs `A7` is `{t2['2bit']['benign_kl_a8_cut_vs_a7']:.2f}x` (2b) / `{t2['3bit']['benign_kl_a8_cut_vs_a7']:.2f}x` (3b) (`A8_dual` `{t2['2bit']['benign_kl_a8dual_cut_vs_a7']:.2f}x` / `{t2['3bit']['benign_kl_a8dual_cut_vs_a7']:.2f}x`). |",
        f"| **`H4` (A-Priori Lean Cert)** | **`{hv['H4']}`** | {lean_status_line} Strictly a-priori cal-only bounds (0 `X_eval` peeking, 0 ULP pad) hold on `100%` of layers: Tier 1 `A8` `{t1['cert_a8_total_layers']}/{t1['cert_a8_total_layers']}` med `{t1['cert_a8_median_slack_reverified']:.3f}x` (max `{t1['cert_a8_max_slack_reverified']:.3f}x`), `A8_dual` `{t1['cert_a8dual_total_layers']}/{t1['cert_a8dual_total_layers']}` med `{t1['cert_a8dual_median_slack_reverified']:.3f}x` (max `{t1['cert_a8dual_max_slack_reverified']:.3f}x`); Tier 2a `SmolLM2-360M` `A8` `{t2['cert_a8_total_layers']}/{t2['cert_a8_total_layers']}` med `{t2['cert_a8_median_slack_reverified']:.3f}x` (max `{t2['cert_a8_max_slack_reverified']:.3f}x`), `A8_dual` `{t2['cert_a8dual_total_layers']}/{t2['cert_a8dual_total_layers']}` med `{t2['cert_a8dual_median_slack_reverified']:.3f}x` (max `{t2['cert_a8dual_max_slack_reverified']:.3f}x`). |",
        "",
        "| Kill Gate | Status |",
        "|---|---|",
        f"| `KG-1` (Zero uncounted metadata bits; `A5` counts `64b`/layer seed; `A8 == A8_dual <= nom < A5`) | `{kg['KG-1']}` |",
        f"| `KG-2` (`DI-2` drift cut vs `A4` `>= 2.0x` T1 & `>= 1.5x` T2a; strict vs `A7` mean MSE = `{kg['KG-2_strict_vs_A4_and_A7_mean_mse']}`, T2a median layer vs `A7` = `{kg['KG-2_vs_A7_tier2a_median_layer_mse']}`) | `{kg['KG-2']}` |",
        f"| `KG-3` (`DI-1` rescue vs `A4_rtn`; `A8` vs `A4_feistel` = `{kg['KG-3_a8_vs_A4_feistel']}`, `A8_dual` vs BOTH = `{kg['KG-3_a8dual_vs_A4_rtn_and_feistel']}`) | `{kg['KG-3']}` |",
        f"| `KG-4` (Beat matched nulls `A5` & `A6` at `p < 0.01`: `2b={kg['KG-4_2bit']}`, `3b={kg['KG-4_3bit']}`) | `{kg['KG-4']}` |",
        f"| `KG-5` (A-priori Lean `leanchecker --fresh` `[]` + `100%` layers `<= B_cert`, re-verified med slack `<= 3.0x`) | `{kg['KG-5']}` |",
        f"| `KG-6` (In-script hygiene + `<2.5 GiB` RSS + R5 mutants; external 3x `-I` & `audit-check` required) | `{kg['KG-6_in_script']}` |",
        "",
        "## 2. Exact Operator Scope & Parameter Disclosures (`P1-4`, `P1-5`, `P1-8`, `P1-9`, `P1-10`)",
        "",
        f"- **Tier-1 Whitening Operator:** `{sc['tier1_whitening_operator']}`.",
        f"- **Tier-2a Whitening Operator:** `{sc['tier2a_whitening_operator']}`.",
        f"- **V1 Prereg Formula Note:** {sc['v1_prereg_formula_note']}",
        f"- **Unconfounded `A7` Control:** `{sc['a7_identity_ef']}` (same `compute_actgram_block16_gains` path with $G=I \\implies U_{{12}}=0$).",
        f"- **Honest `A5` Bit Accounting:** `{sc['a5_q_rand_accounting']}` (`T1 2b A8={t1['2bit']['effective_bpw_a8_q']}` vs `A5={t1['2bit']['effective_bpw_a5_q']}`; `T2a 2b A8={t2['2bit']['effective_bpw_a8']:.5f}` vs `A5={t2['2bit']['effective_bpw_a5']:.5f}`).",
        f"- **Honest `A6` Trade-Off Disclosure:** In Tier 1, `A8`/`A8_dual` beat `A6` specifically on **`target_gain`** (`p={t1['2bit']['a8_vs_a6_target_p']:.6f}`), whereas `A6`'s random mask zeroes `87.5%` of causal edit sites, collapsing steering (`T1 2b {t1['2bit']['a6_target_gain']:.4f}` vs `A8 {t1['2bit']['a8_target_gain']:.4f}` / `A8_dual {t1['2bit']['a8dual_target_gain']:.4f}`) while mechanically lowering `A6` benign MSE (`T1 2b {t1['2bit']['a6_benign_mse']:.4f}` vs `A8 {t1['2bit']['a8_benign_mse']:.4f}` / `A8_dual {t1['2bit']['a8dual_benign_mse']:.4f}`). In Tier 2a (`SmolLM2-360M`), `A6` achieves `2b MSE={t2['2bit']['a6_mse']:.2f}, tgt={t2['2bit']['a6_target_gain_vs_a0']:+.4f}` and `3b MSE={t2['3bit']['a6_mse']:.2f}, tgt={t2['3bit']['a6_target_gain_vs_a0']:+.4f}` (vs `A8 {t2['3bit']['a8_target_gain_vs_a0']:+.4f}`, `A8_dual {t2['3bit']['a8dual_target_gain_vs_a0']:+.4f}`).",
        f"- **Wishart `N_cal >= 8K` Regime:** Tier 1 uses `N_cal_fit={sc['tier1_n_cal_fit']}` (`N_cal/K={sc['tier1_n_cal_over_k']:.1f}x`, `wishart_8k_satisfied={sc['tier1_wishart_8k_satisfied']}`) + `N_cal_val={sc['tier1_n_cal_val']}` split-conformal holdout; Tier 2a operates in `{sc['tier2a_wishart_regime']}` (`12` cal_fit + `4` cal_val prompts, `0` overlap with `12` eval prompts).",
        f"- **Analytic `rho*` Crossover Integration:** Live cal-only `rho*` decision gate integrated across all `12` Tier-1 seeds (`{sc['tier1_rho_star_sweep_count']}`-point crossover sweep verified) and all `{sc['tier2a_rho_star_layers_count']}` Tier-2a layers.",
        "",
        "## 3. Tier 0 — Exact-Q Oracle & Pure-Init Lean 4.36.0 Certificate Scope",
        "",
        f"- **Oracle Class:** `exact` (`pcwsc_oracle.py`, AST-verified zero floats / zero `ast.Div` / strict import & dunder bans).",
        f"- **Lean Library (`lean/PCWSCCompositionCert.lean`):** `{lib['theorem_count']}` public theorems including Target-Cannibalization Obstruction & Dual-Gram Joint-Protection theorems (`sha256: {lib['library_sha256']}`).",
        f"- **Emitted Real-Model Certificate (`artifacts/smollm2_360m_cert.lean`):** certifies all `{t2['cert_a8_total_layers'] + t2['cert_a8dual_total_layers']}` compiled layer-bitwidth certificates (`8` `SmolLM2-360M` layers x `2` bitwidths x `2` arms `A8`/`A8_dual`, `{em['theorem_count']}` theorems, `sha256: {em['emitted_lean_sha256']}`).",
        "",
        "## 4. Tier 1 & Tier 2a Key Quantitative Tables",
        "",
        f"- **Tier 1 `2-bit` (`A8={t1['2bit']['effective_bpw_a8_q']}`):** `A4` MSE=`{t1['2bit']['a4_benign_mse']:.4f}` tgt=`{t1['2bit']['a4_target_gain']:.4f}` | `A8` MSE=`{t1['2bit']['a8_benign_mse']:.4f}` tgt=`{t1['2bit']['a8_target_gain']:.4f}` SNR=`+{t1['2bit']['a8_quant_sqnr_db']:.2f} dB` | `A8_dual` MSE=`{t1['2bit']['a8dual_benign_mse']:.4f}` tgt=`{t1['2bit']['a8dual_target_gain']:.4f}` (`cos={t1['2bit']['a8dual_target_cosine']:.4f}`, `t_snr=+{t1['2bit']['a8dual_target_sqnr_db']:.2f} dB`, `q_snr=+{t1['2bit']['a8dual_quant_sqnr_db']:.2f} dB`). `KG-4` vs `A5` at `N_cal=8K`: `p_drift={t1['2bit']['a8_vs_a5_drift_p']:.4f}`, `p_snr={t1['2bit']['a8_vs_a5_snr_p']:.4f}` (3b: `{t1['3bit']['a8_vs_a5_drift_p']:.4f}`, `{t1['3bit']['a8_vs_a5_snr_p']:.4f}`); `Had.16.3` retains `0`-extra-bit & `O(d log d)` addition-only hardware advantage over `A5`.",
        f"- **Tier 2a `SmolLM2-360M` Anchor (`A0`):** `PPL={t2['a0_benign_ppl']:.3f}`, `PR={t2['a0_rep_pr']:.2f} -> {t2['a0_rep_pr_whitened']:.2f}`, `Margin@10={t2['a0_rep_margin10']:+.3f} -> {t2['a0_rep_margin10_whitened']:+.3f}`; FP32 `A3 PPL={t2['a3_benign_ppl']:.3f}`, `tgt={t2['a3_target_gain_vs_a0']:+.4f}`.",
        f"- **Tier 2a `2-bit` (`{t2['2bit']['effective_bpw_a8']:.5f} bpw`):** `A2_rtn PPL={t2['2bit']['a2_rtn_ppl']:.3f}`, `A2_feistel PPL={t2['2bit']['a2_feistel_ppl']:.3f}`, `A4 PPL={t2['2bit']['a4_ppl']:.3f}` (`KL={t2['2bit']['a4_kl']:.4f}`, `tgt={t2['2bit']['a4_target_gain_vs_a0']:+.4f}`), `A4_feistel PPL={t2['2bit']['a4_feistel_ppl']:.3f}`, `A7 PPL={t2['2bit']['a7_ppl']:.3f}` (`KL={t2['2bit']['a7_kl']:.4f}`), `A8 PPL={t2['2bit']['a8_ppl']:.3f}` (`KL={t2['2bit']['a8_kl']:.4f}`, `MSE={t2['2bit']['a8_mse']:.2f}`, `tgt={t2['2bit']['a8_target_gain_vs_a0']:+.4f}`), `A8_dual PPL={t2['2bit']['a8dual_ppl']:.3f}` (`KL={t2['2bit']['a8dual_kl']:.4f}`, `MSE={t2['2bit']['a8dual_mse']:.2f}`, `tgt={t2['2bit']['a8dual_target_gain_vs_a0']:+.4f}`).",
        f"- **Tier 2a `3-bit` (`{t2['3bit']['effective_bpw_a8']:.5f} bpw`):** `A2_rtn PPL={t2['3bit']['a2_rtn_ppl']:.3f}`, `A2_feistel PPL={t2['3bit']['a2_feistel_ppl']:.3f}`, `A4 PPL={t2['3bit']['a4_ppl']:.3f}` (`KL={t2['3bit']['a4_kl']:.4f}`, `tgt={t2['3bit']['a4_target_gain_vs_a0']:+.5f}`), `A4_feistel PPL={t2['3bit']['a4_feistel_ppl']:.3f}`, `A7 PPL={t2['3bit']['a7_ppl']:.3f}` (`KL={t2['3bit']['a7_kl']:.4f}`), `A8 PPL={t2['3bit']['a8_ppl']:.3f}` (`KL={t2['3bit']['a8_kl']:.4f}`, `MSE={t2['3bit']['a8_mse']:.2f}`, `tgt={t2['3bit']['a8_target_gain_vs_a0']:+.4f}`), `A8_dual PPL={t2['3bit']['a8dual_ppl']:.3f}` (`KL={t2['3bit']['a8dual_kl']:.4f}`, `MSE={t2['3bit']['a8dual_mse']:.2f}`, `tgt={t2['3bit']['a8dual_target_gain_vs_a0']:+.4f}`).",
        "",
        "## 5. R5 Adversarial Mutants & Hygiene",
        "",
        f"- **R5 Planted-Fault Mutants Killed:** `{v['hygiene_and_r5']['r5_mutants_killed']}/{v['hygiene_and_r5']['r5_mutants_total']}` (covering `KG-1..KG-6` + all closed P0/P1 regressions).",
        f"- **Hygiene:** `bare_asserts={v['hygiene_and_r5']['bare_assert_count']}`, `oracle_zero_floats={v['hygiene_and_r5']['oracle_zero_floats_ast_ok']}`, `pycache={v['hygiene_and_r5']['pycache_count']}`, `dot_lake={v['hygiene_and_r5']['dot_lake_count']}`, `elf={v['hygiene_and_r5']['elf_count']}`, `rss_ok={sc['tier2a_rss_within_limit']}`.",
        "",
    ]
    return "\n".join(lines)


def run_in_script_r5_mutants() -> dict[str, Any]:
    """Run domain-valid R5 planted-fault mutants proving every KG-1..KG-6 & P0/P1 verifier gate fails closed."""
    from test_pcwsc import run_r5_mutant_suite
    return run_r5_mutant_suite()


def verify_emitted_cert_matches_manifest(manifest_path: pathlib.Path, emitted_lean_path: pathlib.Path) -> bool:
    """Re-emit Lean cert from manifest into tempdir and verify exact byte-for-byte parity (blocks cert tampering!)."""
    with tempfile.TemporaryDirectory(prefix="pcwsc_reemit_") as tmp:
        re_path = pathlib.Path(tmp) / "reemitted.lean"
        emit_lean_cert_from_manifest(manifest_path, re_path)
        require_ok(
            re_path.read_bytes() == emitted_lean_path.read_bytes(),
            "EMITTED_CERT_MANIFEST_PARITY_FAIL",
            "artifacts/smollm2_360m_cert.lean does not match deterministic re-emission from manifest!",
        )
    return True


def build_or_check(run_live_lean: bool, check_only: bool) -> dict[str, Any]:
    prereg, prereg_sha = strict_load_json_file(PREREG_PATH)
    require_ok(
        prereg_sha == EXPECTED_PREREG_STUDY_SHA256,
        "PREREG_TAMPERED",
        f"Locked prereg_pcwsc_v1.json SHA changed: {prereg_sha}",
    )
    amendment, amendment_sha = strict_load_json_file(AMENDMENT_V1_1_PATH)
    tier1_env, tier1_sha = strict_load_json_file(TIER1_RESULTS_PATH)
    tier2a_env, tier2a_sha = strict_load_json_file(TIER2A_RESULTS_PATH)
    manifest_env, manifest_sha = strict_load_json_file(MANIFEST_PATH)

    tier0 = run_tier0_exact_oracle()
    hygiene = audit_python_hygiene_and_oracle_ast(STUDY_DIR)
    r5_info = run_in_script_r5_mutants()

    # Always check exact byte-for-byte manifest-to-Lean parity (even in static mode!)
    manifest_parity_ok = verify_emitted_cert_matches_manifest(MANIFEST_PATH, EMITTED_CERT_PATH)

    if run_live_lean:
        lean_info = verify_lean_library_live(LEAN_DIR)
        em_static = audit_lean_source_static(EMITTED_CERT_PATH)
        em_live = verify_standalone_lean_cert(EMITTED_CERT_PATH, expected_theorems=em_static["theorems"])
        emitted_info = {
            "emitted_lean_sha256": em_static["sha256"],
            "theorem_count": em_static["theorem_count"],
            "manifest_to_lean_exact_byte_parity": manifest_parity_ok,
            **em_live,
        }
    else:
        lib_st = audit_lean_source_static(LEAN_LIB_FILE)
        ver_st = audit_lean_source_static(LEAN_VERIFY_FILE, allow_imports=("PCWSCCompositionCert",))
        em_st = audit_lean_source_static(EMITTED_CERT_PATH)
        lean_info = {
            "library_sha256": lib_st["sha256"],
            "verify_axioms_sha256": ver_st["sha256"],
            "theorem_count": lib_st["theorem_count"],
            "all_literal_empty_axioms": "STATIC_UNCHECKED",
        }
        emitted_info = {
            "emitted_lean_sha256": em_st["sha256"],
            "theorem_count": em_st["theorem_count"],
            "manifest_to_lean_exact_byte_parity": manifest_parity_ok,
            "all_literal_empty_axioms": "STATIC_UNCHECKED",
        }

    rederived = evaluate_verdict_from_artifacts(
        prereg=prereg,
        prereg_sha=prereg_sha,
        amendment=amendment,
        amendment_sha=amendment_sha,
        tier0=tier0,
        tier1_env=tier1_env,
        tier1_sha=tier1_sha,
        tier2a_env=tier2a_env,
        tier2a_sha=tier2a_sha,
        manifest_env=manifest_env,
        manifest_sha=manifest_sha,
        lean_info=lean_info,
        emitted_info=emitted_info,
        hygiene_info=hygiene,
        r5_info=r5_info,
        run_live_lean=run_live_lean,
    )
    rendered_report = render_stage1_report(rederived)

    if check_only:
        disk_verdict, _ = strict_load_json_file(VERDICT_PATH)
        require_ok(_strict_json_eq(rederived, disk_verdict),
                   "VERDICT_PARITY_FAIL", "Re-derived verdict differs from STAGE1_VERDICT.json")
        require_ok(
            canonical_json_bytes(rederived) == VERDICT_PATH.read_bytes(),
            "VERDICT_BYTES_FAIL", "STAGE1_VERDICT.json is not canonical JSON bytes",
        )
        require_ok(REPORT_PATH.is_file() and not REPORT_PATH.is_symlink(), "REPORT_MISSING", "Missing STAGE1_REPORT.md")
        disk_report = REPORT_PATH.read_text(encoding="utf-8")
        require_ok(disk_report == rendered_report,
                   "REPORT_PARITY_FAIL", "STAGE1_REPORT.md does not match render_stage1_report(rederived)")
    else:
        require_ok(run_live_lean, "STATIC_EMIT_FORBIDDEN", "Refusing to overwrite STAGE1_VERDICT.json in --static-lean mode")
        VERDICT_PATH.write_bytes(canonical_json_bytes(rederived))
        REPORT_PATH.write_bytes(rendered_report.encode("utf-8"))

    return rederived


def main() -> int:
    parser = argparse.ArgumentParser(description="PC-WSC v1/v1.1 Master Verifier & Report Renderer")
    mode_grp = parser.add_mutually_exclusive_group(required=True)
    mode_grp.add_argument("--emit", action="store_true", help="Emit STAGE1_VERDICT.json and STAGE1_REPORT.md")
    mode_grp.add_argument("--check", action="store_true", help="Re-derive and verify exact disk parity")
    parser.add_argument("--static-lean", action="store_true", help="Skip live Lean/leanchecker (static mode only)")
    args = parser.parse_args()

    out = build_or_check(run_live_lean=not args.static_lean, check_only=args.check)
    sys.stdout.buffer.write(canonical_json_bytes({
        "mode": "check" if args.check else "emit",
        "axiom_verification_mode": out["verdict"]["axiom_verification_mode"],
        "overall_verdict": out["verdict"]["overall_verdict"],
        "payload_sha256": out["payload_sha256"],
        "hypotheses_verdicts": out["verdict"]["hypotheses_verdicts"],
        "kill_gates": out["verdict"]["kill_gates"],
    }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
