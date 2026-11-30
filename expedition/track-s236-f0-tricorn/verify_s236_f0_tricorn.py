"""S236 Foundation-0 Tri-Cornerstone Verifier (`aletheia` x `cave-expedition` x `continuum`).

Performs:
  1. AST exact-Q / pure-int allowlist audit on `s236_exact_core.py` & `oracle_s236_independent.py`
     plus track-wide hygiene (zero CRLF, zero `.pyc`, zero ELF, zero host path leaks, zero bare asserts).
  2. Exact-Q vs independent pure-int oracle cross-check (`_strict_json_eq`).
  3. `lakefile.toml` dict-typed whitelist + `lean-toolchain` + `S236.lean`/`Challenge.lean` + `comparator.json` Gate M3.
  4. Live Lean 4.36.0 `lake build` (isolated tempdir, 0 warnings/errors), Gate M1 (`pure_constructive`
     `[propext, Quot.sound]`, zero `Classical.choice`), and Gate M2 on all 5 `.lean` modules.
  5. Writes / `--check` re-derives `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` with strict equality.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib

TRACK_DIR = os.path.dirname(os.path.abspath(__file__))
if TRACK_DIR not in sys.path:
    sys.path.insert(0, TRACK_DIR)

import aletheia_constructive_gate as gate  # noqa: E402
import oracle_s236_independent as oracle  # noqa: E402
import s236_exact_core as core  # noqa: E402

PURE_Q_IMPORTS = {
    "s236_exact_core.py": frozenset({"__future__", "fractions"}),
    "oracle_s236_independent.py": frozenset({"__future__"}),
}
BANNED_NAMES = frozenset({
    "float", "complex", "round", "divmod", "pow", "eval", "exec", "compile",
    "__import__", "getattr", "setattr", "delattr", "globals", "locals", "vars",
    "builtins", "open", "os", "sys", "subprocess", "pathlib", "importlib",
    "operator", "math", "json", "tempfile", "ctypes", "shutil", "socket",
})
BANNED_ATTRS = frozenset({
    "__globals__", "__builtins__", "__subclasses__", "__class__", "__base__",
    "__bases__", "__mro__", "__dict__", "__getattribute__", "__reduce__",
    "__new__", "__truediv__", "__rtruediv__", "__itruediv__", "__pow__", "__float__",
})
LEAN_FILES = (
    "GaugeShadow.lean",
    "SchurOmitted.lean",
    "TuranTrace.lean",
    "CircCSS.lean",
    "HalfTie.lean",
)
LAKEFILE_TOP_KEYS = frozenset({"name", "version", "defaultTargets", "lean_lib"})
LAKEFILE_LIB_KEYS = frozenset({"name", "globs"})
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
HOST_NEEDLES = (
    "/" + "ho" + "me/",
    "/" + "Us" + "ers/",
    "/" + "ro" + "ot/",
    "C:" + "\\Us" + "ers\\",
    "C:" + "/Us" + "ers/",
    "/mnt/" + "c/Us" + "ers/",
)


class VerifyError(Exception):
    """Fail-closed verification error."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(code + ": " + detail)
        self.code = code
        self.detail = detail


def _strict_json_eq(a: object, b: object) -> bool:
    """Type-exact equality (never equates `True == 1` or `False == 0`)."""
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    return a == b


def canonical_json_bytes(obj: object) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")


def _read_bytes_strict(path: str) -> bytes:
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
    try:
        fd = os.open(path, flags)
    except OSError as exc:
        raise VerifyError("FAIL_IO", type(exc).__name__ + " " + os.path.basename(path)) from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise VerifyError("FAIL_IO", "not regular: " + os.path.basename(path))
        chunks = []
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _write_bytes_atomic(path: str, data: bytes) -> None:
    tmp = path + ".tmp." + str(os.getpid())
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
    fd = os.open(tmp, flags, 0o644)
    try:
        try:
            os.write(fd, data)
        finally:
            os.close(fd)
        os.replace(tmp, path)
    except BaseException:
        if os.path.exists(tmp):
            os.unlink(tmp)
        raise


def audit_pure_q_ast(filename: str) -> dict:
    """Enforce exact-Q / pure-int AST allowlists on a core or oracle module."""
    path = os.path.join(TRACK_DIR, filename)
    src = gate.read_text_strict(path)
    try:
        tree = ast.parse(src, filename=filename)
    except SyntaxError as exc:
        raise VerifyError("FAIL_AST_SYNTAX", filename) from exc
    allowed_imports = PURE_Q_IMPORTS[filename]
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            raise VerifyError("FAIL_NONEXACT_LITERAL", filename + ":" + str(node.lineno))
        if isinstance(node, (ast.Div, ast.Pow)):
            raise VerifyError("FAIL_FORBIDDEN_OP", filename + ":" + type(node).__name__)
        if isinstance(node, ast.Assert):
            raise VerifyError("FAIL_BARE_ASSERT", filename + ":" + str(node.lineno))
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".", 1)[0] not in allowed_imports:
                    raise VerifyError("FAIL_FORBIDDEN_IMPORT", filename + ":" + alias.name)
        if isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".", 1)[0]
            if node.level != 0 or mod not in allowed_imports:
                raise VerifyError("FAIL_FORBIDDEN_IMPORT", filename + ":" + (node.module or "."))
            if mod == "fractions":
                for alias in node.names:
                    if alias.name != "Fraction":
                        raise VerifyError("FAIL_FORBIDDEN_IMPORT", filename + ":fractions." + alias.name)
        if isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            raise VerifyError("FAIL_BANNED_NAME", filename + ":" + node.id)
        if isinstance(node, ast.Attribute) and node.attr in BANNED_ATTRS:
            raise VerifyError("FAIL_BANNED_ATTR", filename + ":" + node.attr)
    return {"file": filename, "status": "PASS", "allowed_imports": sorted(allowed_imports)}


def audit_lakefile_and_toolchain(lean_dir: str) -> dict:
    tc = gate.read_text_strict(os.path.join(lean_dir, "lean-toolchain")).strip()
    if tc != EXPECTED_TOOLCHAIN:
        raise VerifyError("FAIL_TOOLCHAIN", tc)
    raw_toml = gate.read_text_strict(os.path.join(lean_dir, "lakefile.toml"))
    try:
        manifest = tomllib.loads(raw_toml)
    except tomllib.TOMLDecodeError as exc:
        raise VerifyError("FAIL_LAKEFILE_TOML", str(exc)) from exc
    if type(manifest) is not dict or not set(manifest.keys()) <= LAKEFILE_TOP_KEYS:
        raise VerifyError("FAIL_LAKEFILE_KEYS", str(sorted(manifest.keys())))
    if "require" in manifest or "packages" in manifest:
        raise VerifyError("FAIL_EXTERNAL_PACKAGES", "external packages forbidden")
    libs = manifest.get("lean_lib", [])
    if type(libs) is not list or not libs:
        raise VerifyError("FAIL_LAKEFILE_LIBS", "missing lean_lib")
    for lib in libs:
        if type(lib) is not dict or not set(lib.keys()) <= LAKEFILE_LIB_KEYS:
            raise VerifyError("FAIL_LAKEFILE_LIB_KEYS", repr(lib))
        if "globs" in lib and (type(lib["globs"]) is not list or not all(type(g) is str for g in lib["globs"])):
            raise VerifyError("FAIL_LAKEFILE_LIB_KEYS", "bad globs")
    return {"toolchain": tc, "external_packages": 0, "status": "PASS"}


def run_lake_build(lean_dir: str, lake_bin: str, timeout_s: int = 300) -> dict:
    """Run isolated `lake build` in a temporary copy (no `.lake` left in `lean_dir`); fail on warnings/errors."""
    if not os.path.exists(lake_bin):
        raise VerifyError("FAIL_LAKE_BUILD", "missing lake binary")
    with tempfile.TemporaryDirectory() as td:
        work_lean = os.path.join(td, "lean")
        shutil.copytree(lean_dir, work_lean, ignore=shutil.ignore_patterns(".lake"))
        env = {
            "PATH": os.path.dirname(lake_bin) + ":/usr/bin:/bin",
            "HOME": os.environ.get("HOME", "/nonexistent"),
            "LC_ALL": "C.UTF-8",
        }
        try:
            proc = subprocess.run(
                [lake_bin, "build"],
                cwd=work_lean,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                env=env,
                check=False,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            raise VerifyError("FAIL_LAKE_BUILD", type(exc).__name__) from exc
        combined = proc.stdout + proc.stderr
        if proc.returncode != 0:
            raise VerifyError("FAIL_LAKE_BUILD", "rc=" + str(proc.returncode) + " " + combined[:300])
        clean_out = re.sub(r"\x1b\[[0-9;]*[mK]", "", combined)
        if re.search(r"(?m)^\s*(?:(?:warning|error):|[^:\n]+:\d+:\d+:\s*(?:warning|error):)", clean_out):
            raise VerifyError("FAIL_LAKE_WARNINGS", combined[:300])
    return {"status": "PASS", "warnings": 0, "errors": 0}


def audit_hygiene(track_dir: str) -> dict:
    """Walk track_dir (no symlink following); measure and enforce zero .pyc, ELF, CRLF, host path leaks, symlinks, bare asserts."""
    hashes: dict[str, str] = {}
    scanned = 0
    pyc_count = 0
    crlf_count = 0
    host_leaks = 0
    home_val = os.environ.get("HOME", "")
    needles = HOST_NEEDLES + ((home_val,) if len(home_val) > 1 and home_val not in HOST_NEEDLES else ())

    for root, dirs, files in os.walk(track_dir, followlinks=False):
        rel_root = os.path.relpath(root, track_dir)
        for d in sorted(list(dirs)):
            full_d = os.path.join(root, d)
            if os.path.islink(full_d):
                raise VerifyError("FAIL_SYMLINK", os.path.relpath(full_d, track_dir))
            if d == "__pycache__":
                pyc_count += 1
                raise VerifyError("FAIL_PYCACHE", os.path.relpath(full_d, track_dir))
        for fname in sorted(files):
            full_f = os.path.join(root, fname)
            rel_f = os.path.join(rel_root, fname) if rel_root != "." else fname
            if os.path.islink(full_f):
                raise VerifyError("FAIL_SYMLINK", rel_f)
            low = fname.lower()
            if low.endswith((".pyc", ".pyo", ".npy", ".npz", ".pkl")):
                pyc_count += 1
                raise VerifyError("FAIL_BINARY_ARTIFACT", rel_f)
            raw = _read_bytes_strict(full_f)
            if rel_f not in ("STAGE1_VERDICT.json", "STAGE1_REPORT.md"):
                scanned += 1
            if raw.startswith(b"\x7fELF"):
                raise VerifyError("FAIL_ELF", rel_f)
            if b"\r" in raw:
                crlf_count += 1
                raise VerifyError("FAIL_CRLF", rel_f)
            try:
                text = raw.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise VerifyError("FAIL_UTF8", rel_f) from exc
            if any(needle in text for needle in needles):
                host_leaks += 1
                raise VerifyError("FAIL_HOST_PATH_LEAK", rel_f)
            if low.endswith(".py"):
                try:
                    tree = ast.parse(text, filename=rel_f)
                except SyntaxError as exc:
                    raise VerifyError("FAIL_SYNTAX", rel_f) from exc
                for node in ast.walk(tree):
                    if isinstance(node, ast.Assert):
                        raise VerifyError("FAIL_BARE_ASSERT", rel_f + ":" + str(node.lineno))
            if rel_f not in ("STAGE1_VERDICT.json", "STAGE1_REPORT.md"):
                hashes[rel_f] = hashlib.sha256(raw).hexdigest()
    return {
        "files_scanned": scanned,
        "pyc_count": pyc_count,
        "crlf_count": crlf_count,
        "host_leaks": host_leaks,
        "sha256": hashes,
    }


def run_verification(live_lean: bool = True) -> dict:
    ast_audits = [audit_pure_q_ast(f) for f in ("s236_exact_core.py", "oracle_s236_independent.py")]
    core_sum = core.summary()
    oracle_sum = oracle.oracle_summary()
    if not _strict_json_eq(core_sum, oracle_sum):
        raise VerifyError("FAIL_ORACLE_MISMATCH", "exact core and independent oracle disagree")

    lean_dir = os.path.join(TRACK_DIR, "lean")
    lake_info = audit_lakefile_and_toolchain(lean_dir)
    elan_bin = os.path.join(os.environ.get("HOME", "/nonexistent"), ".elan", "bin")
    lean_bin = os.path.join(elan_bin, "lean")
    lake_bin = os.path.join(elan_bin, "lake")

    lean_results: dict[str, dict] = {}
    declared_theorems: set[str] = set()
    axiom_union: set[str] = set()
    total_theorems = 0
    total_nonvacuity = 0
    for fname in LEAN_FILES:
        fpath = os.path.join(lean_dir, "S236", fname)
        src = gate.read_text_strict(fpath)
        m2 = gate.check_self_assumption(src)
        thms = gate.extract_theorems(src)
        declared_theorems.update(t["name"] for t in thms)
        if live_lean:
            m1 = gate.gate_m1_live(fpath, "pure_constructive", lean_bin)
            axiom_union.update(m1["axiom_union"])
            total_theorems += m1["theorems"]
            total_nonvacuity += m1["hypothesis_bundles_with_nonvacuity"]
            lean_results[fname] = {
                "m1_status": m1["status"],
                "m2_status": m2["status"],
                "theorems": m1["theorems"],
                "nonvacuity_bundles": m1["hypothesis_bundles_with_nonvacuity"],
                "axiom_union": m1["axiom_union"],
            }
        else:
            total_theorems += len(thms)
            lean_results[fname] = {
                "m1_status": "NOT_RUN_STATIC_MODE",
                "m2_status": m2["status"],
                "theorems": len(thms),
            }

    spec_root = gate.audit_lean_spec_module(
        os.path.join(lean_dir, "S236.lean"), "pure_constructive", lean_bin if live_lean else None
    )
    spec_challenge = gate.audit_lean_spec_module(
        os.path.join(lean_dir, "S236", "Challenge.lean"), "pure_constructive", lean_bin if live_lean else None
    )
    if live_lean:
        axiom_union.update(spec_root["axiom_union"])
        axiom_union.update(spec_challenge["axiom_union"])

    comp_text = gate.read_text_strict(os.path.join(lean_dir, "comparator.json"))
    m3 = gate.check_comparator_manifest(
        comp_text,
        require_nanoda=True,
        profile="pure_constructive",
        declared_theorems=declared_theorems,
        lean_dir=lean_dir,
    )
    lake_build = run_lake_build(lean_dir, lake_bin) if live_lean else {"status": "NOT_RUN_STATIC_MODE"}

    hygiene = audit_hygiene(TRACK_DIR)
    mode = "live_lean" if live_lean else "static_lean"
    overall = (
        len(ast_audits) == 2
        and lake_info["status"] == "PASS"
        and lake_build["status"] == "PASS"
        and spec_root["status"] == "PASS"
        and spec_challenge["status"] == "PASS"
        and m3["status"] == "PASS"
        and live_lean
        and "Classical.choice" not in axiom_union
        and total_theorems > 0
        and hygiene["pyc_count"] == 0
        and hygiene["crlf_count"] == 0
        and hygiene["host_leaks"] == 0
    )
    return {
        "schema": "s236_f0_tricorn.stage1_verdict.v1",
        "axiom_verification_mode": mode,
        "gate_verification_scope": "in_script" if live_lean else "static_only_live_lean_skipped",
        "overall_pass": overall,
        "ast_audits": ast_audits,
        "exact_q_oracle_parity": True,
        "exact_q_summary": core_sum,
        "lakefile": lake_info,
        "lake_build": lake_build,
        "spec_modules": {"S236.lean": spec_root, "S236/Challenge.lean": spec_challenge},
        "gate_m3_comparator": m3,
        "lean_files": lean_results,
        "lean_total_theorems": total_theorems,
        "lean_total_nonvacuity_bundles": total_nonvacuity,
        "lean_axiom_union": sorted(axiom_union) if live_lean else [],
        "hygiene": hygiene,
    }


def render_stage1_report(verdict: dict) -> str:
    lines = [
        "# Stage-1 Report: S236 Foundation-0 Tri-Cornerstone Track",
        "",
        "- **Mode**: `" + verdict["axiom_verification_mode"] + "` (`" + verdict["gate_verification_scope"] + "`)",
        "- **Overall Pass**: `" + str(verdict["overall_pass"]) + "`",
        "- **Exact-Q vs Independent Oracle Parity**: `" + str(verdict["exact_q_oracle_parity"]) + "`",
        "- **Lake Build**: `" + verdict["lake_build"]["status"] + "`",
        "- **Lean Total Theorems**: `" + str(verdict["lean_total_theorems"]) + "`",
        "- **NonVacuity Bundles Verified**: `" + str(verdict["lean_total_nonvacuity_bundles"]) + "`",
        "- **Lean Axiom Union**: `" + ", ".join(verdict["lean_axiom_union"]) + "`",
        "- **Gate M3 (`comparator.json`)**: `" + verdict["gate_m3_comparator"]["status"] + "` (`enable_nanoda=" + str(verdict["gate_m3_comparator"]["enable_nanoda"]) + "`, `theorem_names=" + str(verdict["gate_m3_comparator"]["theorem_names"]) + "`)",
        "- **Hygiene**: `files_scanned=" + str(verdict["hygiene"]["files_scanned"]) + "`, `pyc_count=" + str(verdict["hygiene"]["pyc_count"]) + "`, `host_leaks=" + str(verdict["hygiene"]["host_leaks"]) + "`",
        "",
        "## Lean Modules",
    ]
    for fname, info in sorted(verdict["lean_files"].items()):
        lines.append("- `" + fname + "`: `m1=" + info["m1_status"] + "`, `m2=" + info["m2_status"] + "`, `theorems=" + str(info["theorems"]) + "`")
    lines.append("")
    lines.append("## Exact-Q & Integer Highlights")
    lines.append("- `BB144`: `n=" + str(verdict["exact_q_summary"]["bb144"]["n"]) + "`, `entries=" + str(verdict["exact_q_summary"]["bb144"]["entries"]) + "`, `nonzero=" + str(verdict["exact_q_summary"]["bb144"]["nonzero"]) + "`, `rank_x=" + str(verdict["exact_q_summary"]["bb144"]["rank_x"]) + "`, `rank_z=" + str(verdict["exact_q_summary"]["bb144"]["rank_z"]) + "`, `k=" + str(verdict["exact_q_summary"]["bb144"]["k"]) + "`")
    lines.append("- `Half-tie (q=3329)`: `witnesses=" + str(verdict["exact_q_summary"]["half_tie"]["3329"]["witnesses"]) + "`, `naive_eq_rhu_all=" + str(verdict["exact_q_summary"]["half_tie"]["3329"]["naive_eq_rhu_all"]) + "`")
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="S236 Foundation-0 Tri-Cornerstone Verifier")
    parser.add_argument("--check", action="store_true", help="Re-derive and verify disk STAGE1_VERDICT.json & STAGE1_REPORT.md")
    parser.add_argument("--static-lean", action="store_true", help="Skip live Lean elaboration (marks overall_pass=False)")
    args = parser.parse_args(argv)
    live_lean = not args.static_lean
    verdict = run_verification(live_lean=live_lean)
    report = render_stage1_report(verdict)
    v_path = os.path.join(TRACK_DIR, "STAGE1_VERDICT.json")
    r_path = os.path.join(TRACK_DIR, "STAGE1_REPORT.md")
    if args.check:
        disk_v_bytes = _read_bytes_strict(v_path)
        disk_v = gate.loads_strict(disk_v_bytes.decode("utf-8"))
        disk_r = gate.read_text_strict(r_path)
        if not _strict_json_eq(verdict, disk_v) or canonical_json_bytes(verdict) != disk_v_bytes:
            raise VerifyError("FAIL_CHECK_VERDICT_DRIFT", "re-derived verdict differs from STAGE1_VERDICT.json")
        if report != disk_r:
            raise VerifyError("FAIL_CHECK_REPORT_DRIFT", "re-derived report differs from STAGE1_REPORT.md")
        print("CHECK_PASS theorems=" + str(verdict["lean_total_theorems"]) + " axioms=" + ",".join(verdict["lean_axiom_union"]))
        return 0 if verdict["overall_pass"] else 1
    _write_bytes_atomic(v_path, canonical_json_bytes(verdict))
    _write_bytes_atomic(r_path, report.encode("utf-8"))
    print("WRITE_PASS theorems=" + str(verdict["lean_total_theorems"]) + " axioms=" + ",".join(verdict["lean_axiom_union"]))
    return 0 if verdict["overall_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
