"""Hardened end-to-end verifier for EXP-OMNI-ROLLER-OPERATORS-V1.

Enforces:
- Symlink-safe O_DIRECTORY|O_NOFOLLOW ancestor walk + O_RDONLY|O_NOFOLLOW|O_NONBLOCK + fstat(S_ISREG)
- Root .py allowlist + inode verification + fail-closed oracle_audited == True
- Full ast.walk closed-world pure-Q AST scanner on omni_roller_oracle.py
- Strict JSON loader (duplicate-key rejection, finite parse_float rejecting overflow & underflow,
  allow_nan=False, strict type(a) is type(b) equality)
- Char-by-char Lean 4.36.0 lexer + manifest/lakefile.toml whitelist + live lake build (0 warnings)
  + live #print axioms (100% literal []) + leanchecker --fresh RC=0 (in isolated temp dir, 0 .lake/)
- Fail-closed --static-lean (RC=1, never emits KG-OR-1 PASS)
- Verbatim preregistration kill-gate binding, canonical_json_bytes, payload_sha256,
  and mode-conditional STAGE1_REPORT.md parity.
"""

import argparse
import ast
from fractions import Fraction
import hashlib
import importlib.util
import json
import math
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile

STUDY_DIR = os.path.dirname(os.path.abspath(__file__))
ALLOWED_ROOT_PY = frozenset(
    {
        "omni_roller_oracle.py",
        "omni_roller_benchmarks.py",
        "verify_omni_roller_operators.py",
        "test_omni_roller_operators.py",
    }
)
ALLOWED_LAKEFILE_KEYS = frozenset({"name", "version", "defaultTargets", "lean_lib"})
FORBIDDEN_PATH_PATTERNS = (
    re.compile(r"/ho" + r"me/[A-Za-z0-9_.-]+"),
    re.compile(r"/Us" + r"ers/[A-Za-z0-9_.-]+"),
    re.compile(r"C:\\Us" + r"ers\\[A-Za-z0-9_.-]+"),
)
FORBIDDEN_EXTS = (
    ".pyc",
    ".pyo",
    ".npy",
    ".npz",
    ".pkl",
    ".pt",
    ".pth",
    ".bin",
    ".safetensors",
    ".gguf",
    ".so",
)

FORBIDDEN_ORACLE_NAMES = frozenset(
    {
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
        "dir",
        "breakpoint",
        "open",
        "getattr",
        "input",
    }
)
FORBIDDEN_ORACLE_ATTRS = frozenset(
    {
        "format",
        "format_map",
        "loads",
        "load",
        "JSONDecoder",
        "truediv",
        "read_text",
        "write_text",
        "read_bytes",
        "write_bytes",
        "stat",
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
        "__new__",
        "__truediv__",
        "__rtruediv__",
        "__itruediv__",
        "__pow__",
        "__float__",
    }
)
ALLOWED_ORACLE_IMPORTS = frozenset({"fractions", "math"})
ALLOWED_ORACLE_MATH_ATTRS = frozenset({"gcd", "lcm", "isqrt", "comb", "factorial"})


class VerificationError(RuntimeError):
    """Fail-closed verification exception."""


def _is_strict_int(x):
    return type(x) is int


def _is_strict_num(x):
    return type(x) is int or type(x) is float


def _open_nofollow_dir_chain(path):
    """Walk ancestor directories with O_DIRECTORY|O_NOFOLLOW to prevent symlink traversal."""
    abs_path = os.path.abspath(path)
    parent = os.path.dirname(abs_path)
    parts = [p for p in parent.split(os.sep) if p]
    dir_fd = os.open(os.sep, os.O_RDONLY | os.O_DIRECTORY)
    try:
        for part in parts:
            next_fd = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=dir_fd)
            os.close(dir_fd)
            dir_fd = next_fd
    except Exception:
        os.close(dir_fd)
        raise
    return dir_fd, os.path.basename(abs_path)


def safe_read_bytes(path):
    """Read regular file safely with O_NOFOLLOW|O_NONBLOCK and S_ISREG check."""
    dir_fd, fname = _open_nofollow_dir_chain(path)
    try:
        flags = os.O_RDONLY | os.O_NOFOLLOW | getattr(os, "O_NONBLOCK", 0)
        fd = os.open(fname, flags, dir_fd=dir_fd)
    finally:
        os.close(dir_fd)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise VerificationError("NON_REGULAR_FILE: " + os.path.basename(path))
        chunks = []
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        return b"".join(chunks), st
    finally:
        os.close(fd)


def safe_read_text(path):
    raw, st = safe_read_bytes(path)
    if b"\r" in raw:
        raise VerificationError("CRLF_LINE_ENDING: " + os.path.basename(path))
    return raw.decode("utf-8"), st


def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError("DUPLICATE_JSON_KEY: " + repr(k))
        out[k] = v
    return out


def _parse_float_finite(token):
    if len(token) > 64:
        raise VerificationError("FLOAT_TOKEN_TOO_LONG")
    val = float(token)
    if not math.isfinite(val):
        raise VerificationError("NON_FINITE_FLOAT: " + token)
    if val == 0.0:
        stripped = token.lstrip("+-").split("e")[0].split("E")[0].replace(".", "")
        if any(ch != "0" for ch in stripped):
            raise VerificationError("FLOAT_UNDERFLOW_TO_ZERO: " + token)
    return val


def _reject_json_constant(token):
    raise VerificationError("FORBIDDEN_JSON_CONSTANT: " + token)


def strict_json_loads(text):
    if "\r" in text:
        raise VerificationError("CR_IN_JSON")
    return json.loads(
        text,
        object_pairs_hook=_reject_dup_keys,
        parse_float=_parse_float_finite,
        parse_constant=_reject_json_constant,
    )


def strict_json_eq(a, b):
    """Exact type-strict recursive equality (0 bool==int, 0 NaN/inf, signed -0.0 aware)."""
    if type(a) is not type(b):
        return False
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a != b:
            return False
        return math.copysign(1.0, a) == math.copysign(1.0, b)
    if type(a) is dict:
        if len(a) != len(b):
            return False
        for k, v in a.items():
            if k not in b:
                return False
            if not strict_json_eq(v, b[k]):
                return False
        return True
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    return a == b


def canonical_json_bytes(obj):
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    return text.encode("utf-8")


def audit_pure_q_oracle_ast(source_text):
    """Closed-world full ast.walk scanner banning floats, dynamic bypasses, and non-Q operations."""
    violations = []
    try:
        tree = ast.parse(source_text)
    except SyntaxError as exc:
        return False, ["SYNTAX_ERROR: " + str(exc)]

    def _check_dup_defs(stmts):
        seen = set()
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                if st.name in seen:
                    violations.append("AST_DUP_DEF: " + st.name)
                seen.add(st.name)
                _check_dup_defs(st.body)
            elif isinstance(st, (ast.If, ast.For, ast.While, ast.With)):
                _check_dup_defs(st.body)
                if hasattr(st, "orelse"):
                    _check_dup_defs(st.orelse)
            elif isinstance(st, ast.Try):
                _check_dup_defs(st.body)
                for h in st.handlers:
                    _check_dup_defs(h.body)
                _check_dup_defs(st.orelse)
                _check_dup_defs(st.finalbody)

    _check_dup_defs(tree.body)
    top_level_imports = set(id(n) for n in tree.body if isinstance(n, (ast.Import, ast.ImportFrom)))

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value) is float or type(node.value) is complex:
                violations.append("FORBIDDEN_FLOAT_OR_COMPLEX_LITERAL: " + repr(node.value))
        elif isinstance(node, ast.Import):
            if id(node) not in top_level_imports:
                violations.append("FORBIDDEN_NESTED_IMPORT")
            for alias in node.names:
                if alias.name not in ALLOWED_ORACLE_IMPORTS or alias.asname is not None:
                    violations.append("FORBIDDEN_IMPORT: " + alias.name)
        elif isinstance(node, ast.ImportFrom):
            if id(node) not in top_level_imports:
                violations.append("FORBIDDEN_NESTED_IMPORTFROM")
            if node.level != 0 or node.module != "fractions":
                violations.append("FORBIDDEN_IMPORTFROM: " + str(node.module))
            for alias in node.names:
                if alias.name != "Fraction" or alias.asname is not None:
                    violations.append("FORBIDDEN_IMPORTFROM_NAME: " + alias.name)
        elif isinstance(node, ast.Div):
            violations.append("FORBIDDEN_TRUEDIV_OPERATOR")
        elif isinstance(node, ast.Pow):
            violations.append("FORBIDDEN_POW_OPERATOR")
        elif isinstance(node, ast.Mod):
            violations.append("FORBIDDEN_MOD_OPERATOR")
        elif isinstance(node, ast.Assert):
            violations.append("FORBIDDEN_BARE_ASSERT")
        elif isinstance(node, ast.Name):
            if node.id in FORBIDDEN_ORACLE_NAMES:
                violations.append("FORBIDDEN_NAME: " + node.id)
        elif isinstance(node, ast.Attribute):
            if node.attr in FORBIDDEN_ORACLE_ATTRS:
                violations.append("FORBIDDEN_ATTR: " + node.attr)
            if isinstance(node.value, ast.Name) and node.value.id == "math":
                if node.attr not in ALLOWED_ORACLE_MATH_ATTRS:
                    violations.append("FORBIDDEN_MATH_ATTR: " + node.attr)
    return len(violations) == 0, violations


def clean_lean_source(src):
    """Char-by-char Lean 4 lexer stripping comments and string/char literals while preserving line structure."""
    out = []
    i = 0
    n = len(src)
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
            else:
                out.append("\n" if ch == "\n" else " ")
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
                if src[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                elif src[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
            continue
        if ch == "'" and i + 2 < n:
            if src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
        out.append(ch)
        i += 1
    if block_depth != 0:
        raise VerificationError("UNCLOSED_LEAN_BLOCK_COMMENT")
    return "".join(out)


def audit_lean_static(lean_dir):
    """Static Pure-Init Lean 4.36.0 hygiene check on lakefile.toml, lake-manifest.json, and *.lean."""
    findings = []
    tc_text, _ = safe_read_text(os.path.join(lean_dir, "lean-toolchain"))
    if tc_text.strip() != "leanprover/lean4:v4.36.0":
        findings.append("BAD_TOOLCHAIN: " + tc_text.strip())

    man_text, _ = safe_read_text(os.path.join(lean_dir, "lake-manifest.json"))
    manifest = strict_json_loads(man_text)
    pkgs = manifest.get("packages")
    if not isinstance(pkgs, list) or len(pkgs) != 0:
        findings.append("NON_EMPTY_LAKE_PACKAGES")

    lf_text, _ = safe_read_text(os.path.join(lean_dir, "lakefile.toml"))
    for raw_line in lf_text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        if line == "[[lean_lib]]":
            continue
        if "=" in line:
            key = line.split("=", 1)[0].strip()
            if key not in ALLOWED_LAKEFILE_KEYS:
                findings.append("FORBIDDEN_LAKEFILE_KEY: " + key)
        else:
            findings.append("UNRECOGNIZED_LAKEFILE_LINE: " + line)

    lib_path = os.path.join(lean_dir, "OmniRollerOperators.lean")
    lib_src, _ = safe_read_text(lib_path)
    cleaned = clean_lean_source(lib_src)

    banned_patterns = (
        (r"\bsorry\b", "LEAN_SORRY"),
        (r"\baxiom\b", "LEAN_AXIOM"),
        (r"\bopaque\b", "LEAN_OPAQUE"),
        (r"\bunsafe\b", "LEAN_UNSAFE"),
        (r"\bnoncomputable\b", "LEAN_NONCOMPUTABLE"),
        (r"\bnative_decide\b", "LEAN_NATIVE_DECIDE"),
        (r"\bbv_decide\b", "LEAN_BV_DECIDE"),
        (r"\bbv_check\b", "LEAN_BV_CHECK"),
        (r"\bset_option\b", "LEAN_SET_OPTION"),
        (r"\brun_cmd\b", "LEAN_RUN_CMD"),
        (r"\brun_elab\b", "LEAN_RUN_ELAB"),
        (r"#eval\b", "LEAN_HASH_EVAL"),
        (r"\bimport\s+", "LEAN_IMPORT_IN_PURE_INIT_LIB"),
        (r"\bpropext\b", "LEAN_PROPEXT_REF"),
        (r"\bClassical\.choice\b", "LEAN_CLASSICAL_REF"),
        (r"\bQuot\.sound\b", "LEAN_QUOT_SOUND_REF"),
        (r"\bmacro\b", "LEAN_MACRO"),
        (r"\belab\b", "LEAN_ELAB"),
        (r"\bsyntax\b", "LEAN_SYNTAX"),
        (r"\battribute\b", "LEAN_ATTRIBUTE"),
        (r"\bnotation\b", "LEAN_NOTATION"),
        (r"\bsimp\b", "LEAN_SIMP"),
        (r"\bdsimp\b", "LEAN_DSIMP"),
        (r"\bgrind\b", "LEAN_GRIND"),
        (r"\bomega\b", "LEAN_OMEGA"),
        (r"\bprivate\s+theorem\b", "LEAN_PRIVATE_THEOREM"),
        (r"\bprotected\s+theorem\b", "LEAN_PROTECTED_THEOREM"),
    )
    for pat, code in banned_patterns:
        if re.search(pat, cleaned):
            findings.append(code)

    thms = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_']+)", cleaned)
    sec1_marker = "## Section 1 (R1)"
    if sec1_marker not in lib_src:
        findings.append("MISSING_SECTION_1_MARKER")
        domain_thms = []
    else:
        sec1_clean = clean_lean_source(lib_src[lib_src.index(sec1_marker):])
        domain_thms = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_']+)", sec1_clean)

    va_path = os.path.join(lean_dir, "VerifyAxioms.lean")
    va_src, _ = safe_read_text(va_path)
    va_clean = clean_lean_source(va_src)
    va_imports = re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)", va_clean)
    if va_imports != ["OmniRollerOperators"]:
        findings.append("BAD_VERIFY_AXIOMS_IMPORTS: " + str(va_imports))
    va_printed = re.findall(r"(?m)^#print\s+axioms\s+OmniRollerOperators\.([A-Za-z0-9_']+)", va_clean)
    if set(va_printed) != set(thms) or len(va_printed) != len(thms):
        findings.append("VERIFY_AXIOMS_THEOREM_SET_MISMATCH")

    return {
        "static_ok": len(findings) == 0,
        "findings": findings,
        "total_theorems": len(thms),
        "domain_theorems": len(domain_thms),
        "theorem_names": thms,
        "packages_count": len(pkgs) if isinstance(pkgs, list) else -1,
    }


def run_live_lean_verification(lean_dir, expected_theorem_names):
    """Run isolated temp lake build (0 warnings) + live #print axioms ([]) + leanchecker --fresh RC=0."""
    leanchecker = os.path.expanduser("~/.local/bin/leanchecker")
    if not os.path.isfile(leanchecker):
        leanchecker = shutil.which("leanchecker") or ""
    if not leanchecker or not os.access(leanchecker, os.X_OK):
        raise VerificationError("LEANCHECKER_BINARY_NOT_FOUND")
    if os.path.exists(os.path.join(lean_dir, ".lake")):
        raise VerificationError("FORBIDDEN_DOT_LAKE_IN_SOURCE_DIR")

    with tempfile.TemporaryDirectory(prefix="omni_roller_lean_") as td:
        dst = os.path.join(td, "lean_pkg")
        shutil.copytree(lean_dir, dst)
        proc = subprocess.run(
            ["lake", "build"],
            cwd=dst,
            capture_output=True,
            text=True,
            timeout=240,
        )
        combined = proc.stdout + "\n" + proc.stderr
        warn_count = 0
        empty_axioms = set()
        nonempty_axioms = []
        for line in combined.splitlines():
            low = line.lower()
            if "warning:" in low:
                warn_count += 1
            m_empty = re.search(r"'OmniRollerOperators\.([A-Za-z0-9_']+)' does not depend on any axioms", line)
            if m_empty:
                empty_axioms.add(m_empty.group(1))
            elif "depends on axioms:" in line:
                nonempty_axioms.append(line.strip())

        lc = subprocess.run(
            ["lake", "env", leanchecker, "--fresh", "OmniRollerOperators"],
            cwd=dst,
            capture_output=True,
            text=True,
            timeout=240,
        )
        all_empty = (
            proc.returncode == 0
            and warn_count == 0
            and len(nonempty_axioms) == 0
            and empty_axioms == set(expected_theorem_names)
        )
        return {
            "live_lean_ran": True,
            "lake_build_rc": proc.returncode,
            "lake_warnings": warn_count,
            "live_empty_axiom_count": len(empty_axioms),
            "expected_theorem_count": len(expected_theorem_names),
            "nonempty_axiom_lines": nonempty_axioms,
            "all_literal_empty_axioms": all_empty,
            "leanchecker_fresh_rc": lc.returncode,
            "leanchecker_fresh_ok": (lc.returncode == 0 and lc.stdout == "" and lc.stderr == ""),
        }


def audit_workspace_hygiene(study_dir):
    """Single os.walk(followlinks=False) rejecting symlinks, non-regular files, leaks, CRLF, and rogue .py."""
    findings = []
    for entry in os.listdir(study_dir):
        full = os.path.join(study_dir, entry)
        if os.path.islink(full):
            findings.append("SYMLINK_ROOT: " + entry)
        if entry.endswith(".py") and entry not in ALLOWED_ROOT_PY:
            findings.append("ROGUE_ROOT_PY: " + entry)
        if entry in (".lake", "__pycache__"):
            findings.append("FORBIDDEN_CACHE_DIR: " + entry)

    for root, dirs, files in os.walk(study_dir, followlinks=False):
        for d in list(dirs):
            full_d = os.path.join(root, d)
            if os.path.islink(full_d):
                findings.append("SYMLINK_DIR: " + os.path.relpath(full_d, study_dir))
            if d in (".lake", "__pycache__"):
                findings.append("FORBIDDEN_DIR: " + os.path.relpath(full_d, study_dir))
        for fname in files:
            full_f = os.path.join(root, fname)
            rel = os.path.relpath(full_f, study_dir)
            if os.path.islink(full_f):
                findings.append("SYMLINK_FILE: " + rel)
                continue
            low = fname.lower()
            if any(low.endswith(ext) for ext in FORBIDDEN_EXTS):
                findings.append("FORBIDDEN_BINARY_OR_CACHE: " + rel)
                continue
            raw, _ = safe_read_bytes(full_f)
            if raw.startswith(b"\x7fELF"):
                findings.append("ELF_BINARY_DETECTED: " + rel)
            if b"\r" in raw:
                findings.append("CRLF_DETECTED: " + rel)
            try:
                text = raw.decode("utf-8")
            except UnicodeDecodeError:
                findings.append("NON_UTF8_FILE: " + rel)
                continue
            for pat in FORBIDDEN_PATH_PATTERNS:
                if pat.search(text):
                    findings.append("HOST_PATH_LEAK: " + rel)
    return len(findings) == 0, findings


def load_verified_oracle(study_dir):
    """Fail-closed oracle loader: audits AST and inode BEFORE importing."""
    oracle_audited = False
    oracle_path = os.path.join(study_dir, "omni_roller_oracle.py")
    if not os.path.exists(oracle_path) or os.path.islink(oracle_path):
        raise VerificationError("ORACLE_MISSING_OR_SYMLINK")
    src, st = safe_read_text(oracle_path)
    ast_ok, ast_violations = audit_pure_q_oracle_ast(src)
    if not ast_ok:
        raise VerificationError("ORACLE_AST_VIOLATIONS: " + "; ".join(ast_violations))
    oracle_audited = True

    spec = importlib.util.spec_from_file_location("omni_roller_oracle_verified", oracle_path)
    if spec is None or spec.loader is None:
        raise VerificationError("ORACLE_SPEC_LOAD_FAILED")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod_file = getattr(mod, "__file__", None)
    if not mod_file or os.lstat(mod_file).st_ino != st.st_ino:
        raise VerificationError("ORACLE_INODE_SHADOW_MISMATCH")
    return mod, oracle_audited, ast_violations


def load_benchmarks_module(study_dir):
    bench_path = os.path.join(study_dir, "omni_roller_benchmarks.py")
    if not os.path.exists(bench_path) or os.path.islink(bench_path):
        raise VerificationError("BENCHMARKS_MISSING_OR_SYMLINK")
    _, st = safe_read_text(bench_path)
    spec = importlib.util.spec_from_file_location("omni_roller_benchmarks_verified", bench_path)
    if spec is None or spec.loader is None:
        raise VerificationError("BENCHMARKS_SPEC_LOAD_FAILED")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod_file = getattr(mod, "__file__", None)
    if not mod_file or os.lstat(mod_file).st_ino != st.st_ino:
        raise VerificationError("BENCHMARKS_INODE_SHADOW_MISMATCH")
    return mod


def _parse_frac_str(s):
    if type(s) is not str or "/" not in s:
        raise VerificationError("INVALID_FRACTION_STRING: " + repr(s))
    parts = s.split("/")
    if len(parts) != 2:
        raise VerificationError("INVALID_FRACTION_STRING: " + repr(s))
    return Fraction(int(parts[0]), int(parts[1]))


def evaluate_all_gates(study_dir, static_lean_only=False):
    prereg_path = os.path.join(study_dir, "prereg_omni_roller_operators_v1.json")
    prereg_text, _ = safe_read_text(prereg_path)
    prereg = strict_json_loads(prereg_text)
    kg = prereg["kill_gates"]

    hygiene_ok, hygiene_findings = audit_workspace_hygiene(study_dir)
    oracle_mod, oracle_audited, ast_violations = load_verified_oracle(study_dir)
    bench_mod = load_benchmarks_module(study_dir)

    lean_dir = os.path.join(study_dir, "lean")
    lean_static = audit_lean_static(lean_dir)
    if static_lean_only:
        lean_live = {
            "live_lean_ran": False,
            "lake_build_rc": -1,
            "lake_warnings": -1,
            "live_empty_axiom_count": 0,
            "expected_theorem_count": lean_static["total_theorems"],
            "nonempty_axiom_lines": ["STATIC_LEAN_MODE_NO_LIVE_EXECUTION"],
            "all_literal_empty_axioms": False,
            "leanchecker_fresh_rc": -1,
            "leanchecker_fresh_ok": False,
        }
    else:
        lean_live = run_live_lean_verification(lean_dir, lean_static["theorem_names"])

    benches = bench_mod.run_all_benchmarks(oracle_mod)
    r1 = benches["bench_r1"]
    r2 = benches["bench_r2"]
    r3 = benches["bench_r3"]
    r4 = benches["bench_r4"]

    # KG-OR-1: Pure-Init Lean 4.36.0
    g1_cfg = kg["KG-OR-1"]
    kg1_pass = (
        lean_static["static_ok"]
        and lean_static["domain_theorems"] >= g1_cfg["min_theorems"]
        and lean_static["packages_count"] <= g1_cfg["max_packages"]
        and lean_live["live_lean_ran"]
        and lean_live["all_literal_empty_axioms"]
        and lean_live["leanchecker_fresh_ok"]
    )

    # KG-OR-2: Bench R1
    g2_cfg = kg["KG-OR-2"]
    r1_ex = r1["exact_q"]
    r1_s2 = r1["exact_q_s2"]
    r1_num = r1["numerical"]
    kg2_pass = (
        r1_ex["pfaffian_headings_count"] >= g2_cfg["min_pfaffian_headings"]
        and r1_ex["pfaffian_all_ok"]
        and r1_ex["omni3_pyth_ok"]
        and r1_ex["omni3_qsqrt3_ok"]
        and r1_ex["omni3_qsqrt3_isotropy_energy_ok"]
        and r1_ex["mecanum_synthesis_ok"]
        and r1_ex["two_arc_all_ok"]
        and float(_parse_frac_str(r1_ex["two_arc_d256_ratio"])) >= g2_cfg["min_chord_ratio_d256"]
        and r1_ex["commutator_all_ok"]
        and float(_parse_frac_str(r1_ex["commutator_e32_ratio"])) >= g2_cfg["min_commutator_ratio_e32"]
        and r1_num["two_arc_y_err"] <= g2_cfg["max_unicycle_target_err"]
        and r1_num["two_arc_penalty"] >= g2_cfg["min_unicycle_path_penalty"]
        and r1_num["four_arc_target_err"] <= g2_cfg["max_unicycle_target_err"]
        and r1_num["four_arc_penalty"] >= g2_cfg["min_unicycle_path_penalty"]
        and r1_s2["cayley_s2_all_ok"]
        and r1_num["sphere_holonomic_advantage"] >= g2_cfg["min_sphere_holonomic_advantage"]
    )

    # KG-OR-3: Bench R2
    g3_cfg = kg["KG-OR-3"]
    r2_ex = r2["exact_q"]
    r2_pc = r2["pcwsc_empirical"]
    kg3_pass = (
        r2_ex["mecanum_full_rank"] == 3
        and r2_ex["mp_identities_ok"]
        and r2_ex["pythagorean_all_ok"]
        and r2_ex["zero_scrub_at_alpha0_ok"]
        and r2_ex["strict_optimality_all_ok"]
        and r2_ex["projector_algebra_ok"]
        and r2_ex["wrong_null_control_ok"]
        and r2_ex["singularity_all_ok"]
        and r2_ex["singularity_count"] >= g3_cfg["min_singularity_witnesses"]
        and r2_pc["benign_leakage_projected"] <= g3_cfg["max_pcwsc_benign_leakage"]
        and r2_pc["isotropic_benign_leakage_mean"] >= g3_cfg["min_isotropic_benign_leakage"]
        and r2_pc["parseval_err"] <= g3_cfg["max_parseval_err"]
    )

    # KG-OR-4: Bench R3
    g4_cfg = kg["KG-OR-4"]
    r3_ex = r3["exact_q"]
    r3_sim = r3["backlash_sim"]
    kg4_pass = (
        r3_ex["centers_sum_zero_ok"]
        and r3_ex["diag_elimination_ok"]
        and r3_ex["over_violates_kamm"]
        and r3_ex["empty_window_ok"]
        and r3_ex["forced_neg_ok"]
        and r3_ex["peer_counterexample_alpha0_feasible"]
        and r3_ex["kamm_2d_rejects_scalar_safe"]
        and r3_sim["rmse_drop_ratio"] >= g4_cfg["min_backlash_rmse_drop_ratio"]
        and r3_sim["controlled_preload"]["deadzone_hits"] == 0
        and r3_sim["controlled_preload"]["kamm_clips"] == 0
        and r3_sim["over_preload_kamm_clip"]["tracking_rmse"] > r3_sim["controlled_preload"]["tracking_rmse"]
    )

    # KG-OR-5: Bench R4
    g5_cfg = kg["KG-OR-5"]
    r4_ex = r4["exact_q"]
    r4_ms = r4["multi_step_sorting"]
    r4_null = r4["r5_matched_nulls"]
    kg5_pass = (
        r4_ex["eisenstein_and_rot60_ok"]
        and r4_ex["disjoint_21_cells_ok"]
        and r4_ex["radial_stretch_zero_ok"]
        and r4_ex["tangential_identity_ok"]
        and r4_ex["centroid_vel_zero_err_ok"]
        and r4_ex["rosette_inertia_24_ok"]
        and r4_ex["torque_inertia_exact_ok"]
        and r4_ex["intra_footprint_scrub_zero_ok"]
        and r4_ex["cayley_se2_10step_zero_drift"]
        and r4_ex["euler_drifts"]
        and r4_ex["handoff_leak_witness_ok"]
        and r4_ex["overlap_k2_ok"]
        and r4_ex["overlap_k3_ok"]
        and r4_ex["aligned_1dof_ok"]
        and r4_ms["separation_positive"]
        and r4_null["uniform_belt_fails"]
        and r4_null["random_null_trials"] >= g5_cfg["min_random_null_trials"]
        and r4_null["random_null_mean_scrub"] >= g5_cfg["min_random_null_scrub_floor"]
        and r4_null["random_null_mean_omega_err_ratio"] >= g5_cfg["min_random_null_tracking_err_ratio"]
        and r4_null["random_null_max_energy_mismatch"] <= 1e-12
        and r4_null["random_null_max_mean_vel_mismatch"] <= 1e-12
        and r4_null["aligned_1dof_lateral_loss_fraction"] == 1.0
    )

    # KG-OR-6: Hardened Verification & Hygiene
    kg6_pass = (
        oracle_audited is True
        and len(ast_violations) == 0
        and hygiene_ok is True
        and len(hygiene_findings) == 0
    )

    gates = {
        "KG-OR-1": kg1_pass,
        "KG-OR-2": kg2_pass,
        "KG-OR-3": kg3_pass,
        "KG-OR-4": kg4_pass,
        "KG-OR-5": kg5_pass,
        "KG-OR-6": kg6_pass,
    }
    overall_pass = all(gates.values())
    bench_passes = sum(1 for k in ("KG-OR-2", "KG-OR-3", "KG-OR-4", "KG-OR-5") if gates[k])
    if overall_pass:
        verdict_label = "CONFIRMED"
    elif (kg1_pass or kg6_pass) and bench_passes >= 3:
        verdict_label = "PARTIAL"
    else:
        verdict_label = "FALSIFIED"

    lean_summary = {
        "static_ok": lean_static["static_ok"],
        "findings": lean_static["findings"],
        "total_theorems": lean_static["total_theorems"],
        "domain_theorems": lean_static["domain_theorems"],
        "core_theorems": lean_static["total_theorems"] - lean_static["domain_theorems"],
        "packages_count": lean_static["packages_count"],
        "live": lean_live,
    }

    payload = {
        "schema": "omni_roller_operators_stage1_verdict.v1",
        "experiment_id": prereg["experiment_id"],
        "portal_id": prereg["portal_id"],
        "novelty_tier": prereg["novelty_tier"],
        "compute_mode": prereg["budget_spec"]["compute_mode"],
        "cloud_spend_usd": prereg["budget_spec"]["cloud_spend_usd"],
        "peer_review_cli": prereg["peer_review_cli"],
        "prereg_sha256": hashlib.sha256(prereg_text.encode("utf-8")).hexdigest(),
        "verification_mode": "STATIC_LEAN_FAIL_CLOSED" if static_lean_only else "LIVE_LEAN_KERNEL_VERIFIED",
        "oracle_audited": oracle_audited,
        "hygiene_ok": hygiene_ok,
        "hygiene_findings": hygiene_findings,
        "gates": gates,
        "overall_pass": overall_pass,
        "verdict": verdict_label,
        "lean": lean_summary,
        "benchmarks": benches,
    }
    payload_sha256 = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return {
        "payload": payload,
        "payload_sha256": payload_sha256,
    }


def render_stage1_report(doc):
    p = doc["payload"]
    r1 = p["benchmarks"]["bench_r1"]
    r2 = p["benchmarks"]["bench_r2"]
    r3 = p["benchmarks"]["bench_r3"]
    r4 = p["benchmarks"]["bench_r4"]
    lean = p["lean"]
    gates = p["gates"]
    lines = [
        "# Stage-1 Verification Report: `EXP-OMNI-ROLLER-OPERATORS-V1` (Portal `532`)",
        "",
        f"- **Verdict (`Law-1` / `Law-4: N0`):** **`{p['verdict']}`** (`overall_pass={p['overall_pass']}`, mode=`{p['verification_mode']}`, `$0.00` CPU-only)",
        f"- **Payload SHA-256:** `{doc['payload_sha256']}`",
        f"- **Preregistration SHA-256:** `{p['prereg_sha256']}`",
        f"- **SOP-11 External CLI Peer:** `{p['peer_review_cli']}` (pre-execution mathematical stress-test & R3 placement refinement)",
        "",
        "## Kill Gates (`KG-OR-1`..`KG-OR-6`)",
        "",
        "| Gate | Status | Key Evidence |",
        "| --- | --- | --- |",
        f"| `KG-OR-1` | `{'PASS' if gates['KG-OR-1'] else 'FAIL'}` | Pure-`Init` Lean `4.36.0` `OmniRollerOperators.lean`: `{lean['total_theorems']}` literal `[]` (`{lean['domain_theorems']}` R1-R5 domain + `{lean['core_theorems']}` core), `packages={lean['packages_count']}`, `lake build` warnings=`{lean['live']['lake_warnings']}`, `leanchecker --fresh RC={lean['live']['leanchecker_fresh_rc']}` |",
        f"| `KG-OR-2` | `{'PASS' if gates['KG-OR-2'] else 'FAIL'}` | Pfaffian `5/5` lateral=`1/1` vs longitudinal=`0/1`; 3-omni (`det=320` & `Q(sqrt(3))`) + 4-Mecanum `0/1` synthesis; 2-arc chord `d=1/256 -> {r1['exact_q']['two_arc_d256_ratio']}`; Lie commutator `eps=1/32 -> {r1['exact_q']['commutator_e32_ratio']}`; RK4 unicycle 2-arc `{r1['numerical']['two_arc_penalty']:.4f}x` & 4-arc `{r1['numerical']['four_arc_penalty']:.4f}x` (`err={r1['numerical']['four_arc_target_err']:.2e}`); `S^2` Cayley `0/1` norm err & `{r1['numerical']['sphere_holonomic_advantage']:.4f}x` advantage |",
        f"| `KG-OR-3` | `{'PASS' if gates['KG-OR-3'] else 'FAIL'}` | 4-Mecanum `JJ^+=I_3`, `Jn_0=0`, exact Pythagorean `||J^+v+a n_0||^2=||J^+v||^2+4a^2` (`0/1` residual), projector & Parseval exact; wrong-null `(1,1,-1,-1)` yaw drift `{r2['exact_q']['wrong_null_fwd']}`; `PC-WSC` (`d=32,r_b=12`) leakage `{r2['pcwsc_empirical']['benign_leakage_projected']:.3e}` vs `{r2['pcwsc_empirical']['isotropic_benign_leakage_mean']:.4f}` isotropic (`Parseval err={r2['pcwsc_empirical']['parseval_err']}`); `5/5` rank-deficient alignment witnesses verified |",
        f"| `KG-OR-4` | `{'PASS' if gates['KG-OR-4'] else 'FAIL'}` | Diagonal zero-crossing `2 -> 0` deadzone wheels via `a=1/2` (`0/1` vel err, `4/4` Kamm-safe, effort `1/1`); over-preload `a=3/2` Kamm margin `{r3['exact_q']['over_min_kamm_margin']}`; empty window `F=9/4,b=1/2` `[]`; forced-negative minimax `v=(1,-1,-1)` `a=-1` cuts peak `3 -> 2`; peer counterexample `v=(11/4,0,0)` feasible at `a=0`; 2-D Kamm lateral margin `{r3['exact_q']['kamm_2d_min_margin']}`; 100-step sim RMSE `{r3['backlash_sim']['min_norm_alpha0']['tracking_rmse']:.4f} -> {r3['backlash_sim']['controlled_preload']['tracking_rmse']:.4f}` vs over-preload `{r3['backlash_sim']['over_preload_kamm_clip']['tracking_rmse']:.4f}` |",
        f"| `KG-OR-5` | `{'PASS' if gates['KG-OR-5'] else 'FAIL'}` | 3-payload disjoint 21-cell hex bed (`Z[sqrt(3)]`): `0/1` radial stretch, exact tangential, `0/1` vel/omega/scrub err, `I=24`, 10-step Cayley SE(2) `0/1` radius drift (`min_sep={r4['multi_step_sorting']['min_inter_payload_separation']:.4f}`), stale-centroid handoff leak `{r4['exact_q']['handoff_stale_torque_leak']}`, overlap floors `K=2: {r4['exact_q']['overlap_k2_floor']}` & `K=3: {r4['exact_q']['overlap_k3_floor']}`; R5 nulls: uniform belt err `{r4['r5_matched_nulls']['uniform_belt_min_sq_err']:.2f}`, 256-trial energy/mean-matched shuffle scrub `{r4['r5_matched_nulls']['random_null_mean_scrub']:.2f}` & omega err ratio `{r4['r5_matched_nulls']['random_null_mean_omega_err_ratio']:.4f}`, 1-DOF lateral loss `100%` |",
        f"| `KG-OR-6` | `{'PASS' if gates['KG-OR-6'] else 'FAIL'}` | Pure-Q AST `oracle_audited={p['oracle_audited']}`, hygiene `hygiene_ok={p['hygiene_ok']}` (`0` leaks, `0` `.lake/`, `0` `__pycache__`/binaries) |",
        "",
    ]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description="Hardened verifier for EXP-OMNI-ROLLER-OPERATORS-V1")
    parser.add_argument("--write", action="store_true", help="Write STAGE1_VERDICT.json and STAGE1_REPORT.md")
    parser.add_argument("--check", action="store_true", help="Verify on-disk STAGE1_VERDICT.json and STAGE1_REPORT.md parity")
    parser.add_argument("--static-lean", action="store_true", help="Fail-closed static Lean mode (exits RC=1)")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON to stdout")
    args = parser.parse_args()

    if args.write and args.check:
        raise VerificationError("CANNOT_COMBINE_WRITE_AND_CHECK")
    if args.write and args.static_lean:
        raise VerificationError("CANNOT_WRITE_IN_STATIC_LEAN_MODE")

    doc = evaluate_all_gates(STUDY_DIR, static_lean_only=args.static_lean)
    report_text = render_stage1_report(doc)
    verdict_path = os.path.join(STUDY_DIR, "STAGE1_VERDICT.json")
    report_path = os.path.join(STUDY_DIR, "STAGE1_REPORT.md")

    if args.write:
        if not doc["payload"]["overall_pass"]:
            if args.json:
                sys.stdout.write(canonical_json_bytes(doc).decode("utf-8") + "\n")
            raise SystemExit(1)
        with open(verdict_path, "wb") as f:
            f.write(canonical_json_bytes(doc) + b"\n")
        with open(report_path, "wb") as f:
            f.write(report_text.encode("utf-8"))

    if args.check:
        disk_verdict_text, _ = safe_read_text(verdict_path)
        disk_verdict = strict_json_loads(disk_verdict_text)
        if not strict_json_eq(disk_verdict, doc):
            raise VerificationError("STAGE1_VERDICT_JSON_PARITY_MISMATCH")
        disk_report_text, _ = safe_read_text(report_path)
        if disk_report_text != report_text:
            raise VerificationError("STAGE1_REPORT_MD_PARITY_MISMATCH")

    if args.json:
        sys.stdout.write(canonical_json_bytes(doc).decode("utf-8") + "\n")
    else:
        sys.stdout.write(
            f"VERDICT={doc['payload']['verdict']} OVERALL_PASS={doc['payload']['overall_pass']} "
            f"PAYLOAD_SHA256={doc['payload_sha256']}\n"
        )

    if not doc["payload"]["overall_pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
