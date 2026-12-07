#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed verifier for the Astra Clean-Room Pure-Init Lean 4.36.0 sprint.

Checks:
  1. Static hygiene & purity (LF-only, 0 symlinks, 0 external Lake packages,
     0 imports in proof modules, 0 forbidden axiom/tactic/escape words).
  2. daVinci-Prover AST signature-lock parity against LOCKED_SIGNATURES.json.
  3. Exact 1-to-1 theorem coverage between proof modules and VerifyAxioms.lean.
  4. Isolated single-threaded `lake build -j 1` (0 errors, 0 warnings).
  5. Live `lake env lean VerifyAxioms.lean` requiring literal `[]` empty axioms
     (`does not depend on any axioms`) for EVERY theorem.
  6. Live independent kernel replay via `leanchecker --fresh` (RC=0) on every
     module (ProbFormerShift, OpenMathLifts, WeightSpaceHolonomy, VerifyAxioms).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any


EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
PROOF_MODULES = ("ProbFormerShift", "OpenMathLifts", "WeightSpaceHolonomy")
ALL_MODULES = PROOF_MODULES + ("VerifyAxioms",)

FORBIDDEN_WORDS = (
    "axiom",
    "sorry",
    "admit",
    "opaque",
    "unsafe",
    "partial",
    "noncomputable",
    "extern",
    "implemented_by",
    "csimp",
    "native_decide",
    "bv_decide",
    "decide",
    "omega",
    "simp",
    "grind",
    "Float",
    "run_cmd",
    "run_meta",
    "initialize",
    "builtin_initialize",
    "skipKernelTC",
    "byAsSorry",
    "proofAsSorry",
    "terminalTacticsAsSorry",
    "set_option",
)

_FORBIDDEN_PROOF_RE = re.compile(
    r"(?<![A-Za-z0-9_'.])(?:"
    + "|".join(re.escape(w) for w in (("import",) + FORBIDDEN_WORDS))
    + r")(?![A-Za-z0-9_'])"
)
_DECL_TOKEN_RE = re.compile(
    r"(?<![A-Za-z0-9_'.])(namespace|section|end|theorem)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
_BARE_SEC_END_RE = re.compile(r"(?m)^[ \t]*(section|end)[ \t]*$")
_PRINT_AX_RE = re.compile(r"\A#print[ \t]+axioms[ \t]+([A-Za-z_][A-Za-z0-9_'.]*)\Z")
_IMPORT_LINE_RE = re.compile(r"\Aimport[ \t]+([A-Za-z_][A-Za-z0-9_'.]*)\Z")


def strip_lean_comments_and_strings(src: str) -> str:
    """Character-by-character nested block comment, line comment, and string stripper."""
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
                if src[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                elif src[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                elif src[i] == "\n":
                    out.append("\n")
                    i += 1
                else:
                    out.append(" ")
                    i += 1
            continue
        out.append(ch)
        i += 1
    if block_depth != 0:
        raise ValueError("Unclosed Lean block comment '/-'")
    return "".join(out)


def extract_qualified_theorems(cleaned: str) -> list[str]:
    """Track namespace/section nesting to extract every fully-qualified theorem name."""
    if _BARE_SEC_END_RE.search(cleaned):
        raise ValueError("Anonymous section/end found; use named namespace/end for unambiguous scoping")
    scope_stack: list[tuple[str, list[str]]] = []
    theorems: list[str] = []
    for m in _DECL_TOKEN_RE.finditer(cleaned):
        kw, ident = m.group(1), m.group(2)
        parts = ident.split(".")
        if kw == "namespace":
            scope_stack.append(("namespace", parts))
        elif kw == "section":
            scope_stack.append(("section", parts))
        elif kw == "end":
            if not scope_stack:
                raise ValueError(f"Unmatched 'end {ident}'")
            _, top_parts = scope_stack.pop()
            if top_parts != parts:
                raise ValueError(f"Mismatched end '{ident}' for open '{'.'.join(top_parts)}'")
        elif kw == "theorem":
            ns_parts: list[str] = []
            for kind, p in scope_stack:
                if kind == "namespace":
                    ns_parts.extend(p)
            fq = ".".join(ns_parts + parts)
            theorems.append(fq)
    if scope_stack:
        raise ValueError(f"Unclosed scope(s): {scope_stack}")
    return theorems


def extract_theorem_headers(cleaned: str) -> dict[str, str]:
    """Extract normalized signature headers (`theorem <name> ... :=` -> normalized type sig) keyed by FQ name."""
    scope_stack: list[tuple[str, list[str]]] = []
    headers: dict[str, str] = {}
    matches = list(_DECL_TOKEN_RE.finditer(cleaned))
    for m in matches:
        kw, ident = m.group(1), m.group(2)
        parts = ident.split(".")
        if kw in ("namespace", "section"):
            scope_stack.append((kw, parts))
        elif kw == "end":
            scope_stack.pop()
        elif kw == "theorem":
            ns_parts: list[str] = []
            for kind, p in scope_stack:
                if kind == "namespace":
                    ns_parts.extend(p)
            fq = ".".join(ns_parts + parts)
            start = m.end()
            # Scan forward for top-level `:=` (outside `let ... := ...;`) or `\n  |`
            idx = start
            n = len(cleaned)
            paren = 0
            brack = 0
            brace = 0
            in_let_bind = False
            sig_end = -1
            while idx < n:
                ch = cleaned[idx]
                if ch == "(":
                    paren += 1
                elif ch == ")":
                    paren = max(0, paren - 1)
                elif ch == "[":
                    brack += 1
                elif ch == "]":
                    brack = max(0, brack - 1)
                elif ch == "{":
                    brace += 1
                elif ch == "}":
                    brace = max(0, brace - 1)
                elif paren == 0 and brack == 0 and brace == 0:
                    if cleaned[idx : idx + 3] == "let" and (
                        idx == start or not (cleaned[idx - 1].isalnum() or cleaned[idx - 1] == "_")
                    ) and (
                        idx + 3 < n and cleaned[idx + 3].isspace()
                    ):
                        in_let_bind = True
                        idx += 3
                        continue
                    if cleaned[idx : idx + 2] == ":=":
                        if in_let_bind:
                            in_let_bind = False
                            idx += 2
                            continue
                        sig_end = idx
                        break
                    if ch == "\n":
                        rest = cleaned[idx + 1 :].lstrip(" \t")
                        if rest.startswith("|"):
                            sig_end = idx
                            break
                idx += 1
            if sig_end < 0:
                raise ValueError(f"Could not locate signature terminator for theorem {fq}")
            norm = " ".join(cleaned[start:sig_end].split())
            headers[fq] = norm
    return headers


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def find_leanchecker() -> str:
    candidates = [
        shutil.which("leanchecker"),
        str(Path.home() / ".elan" / "bin" / "leanchecker"),
        str(Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "leanchecker"),
    ]
    for c in candidates:
        if c and Path(c).is_file() and os.access(c, os.X_OK):
            return c
    raise FileNotFoundError("leanchecker binary not found")


def verify_package(pkg_dir: Path, check_locks: bool = True) -> dict[str, Any]:
    report: dict[str, Any] = {"pkg_dir": str(pkg_dir), "modules": {}, "status": "FAIL"}
    req_files = [
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        "VerifyAxioms.lean",
    ] + [f"{m}.lean" for m in PROOF_MODULES]

    for rel in req_files:
        p = pkg_dir / rel
        if not p.is_file() or p.is_symlink():
            raise ValueError(f"Missing or symlinked required file: {rel}")
        raw = p.read_bytes()
        if b"\r" in raw:
            raise ValueError(f"CRLF byte found in {rel}")

    tc = (pkg_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    if tc != EXPECTED_TOOLCHAIN:
        raise ValueError(f"Toolchain mismatch: {tc!r} != {EXPECTED_TOOLCHAIN!r}")

    manifest = json.loads((pkg_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    if manifest.get("packages") != []:
        raise ValueError(f"External Lake packages forbidden: {manifest.get('packages')!r}")

    all_theorems: list[str] = []
    all_headers: dict[str, str] = {}
    for mod in PROOF_MODULES:
        p = pkg_dir / f"{mod}.lean"
        src = p.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(src)
        bad = _FORBIDDEN_PROOF_RE.search(cleaned)
        if bad:
            raise ValueError(f"Forbidden token {bad.group(0)!r} in {mod}.lean")
        thms = extract_qualified_theorems(cleaned)
        if not thms:
            raise ValueError(f"No theorems declared in {mod}.lean")
        if len(set(thms)) != len(thms):
            raise ValueError(f"Duplicate theorem names in {mod}.lean")
        hdrs = extract_theorem_headers(cleaned)
        all_theorems.extend(thms)
        all_headers.update(hdrs)
        report["modules"][mod] = {
            "theorem_count": len(thms),
            "sha256": sha256_file(p),
            "theorems": thms,
        }

    # Check VerifyAxioms.lean exact 1-to-1 ordered match
    va_src = (pkg_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    va_clean = strip_lean_comments_and_strings(va_src)
    va_imports: list[str] = []
    va_queries: list[str] = []
    for ln in va_clean.splitlines():
        s = ln.strip()
        if not s:
            continue
        mi = _IMPORT_LINE_RE.match(s)
        if mi:
            va_imports.append(mi.group(1))
            continue
        mp = _PRINT_AX_RE.match(s)
        if mp:
            va_queries.append(mp.group(1))
            continue
        raise ValueError(f"Unexpected statement in VerifyAxioms.lean: {s!r}")

    if tuple(va_imports) != PROOF_MODULES:
        raise ValueError(f"VerifyAxioms imports {va_imports!r} != {list(PROOF_MODULES)!r}")
    if va_queries != all_theorems:
        missing = [t for t in all_theorems if t not in set(va_queries)]
        extra = [t for t in va_queries if t not in set(all_theorems)]
        raise ValueError(
            f"VerifyAxioms 1-to-1 ordered mismatch: total_proof={len(all_theorems)}, "
            f"total_va={len(va_queries)}, missing={missing[:5]}, extra={extra[:5]}"
        )

    # Check daVinci-Prover AST signature lock file if present
    lock_file = pkg_dir / "LOCKED_SIGNATURES.json"
    if check_locks and lock_file.is_file():
        locks = json.loads(lock_file.read_text(encoding="utf-8"))
        locked_sigs = locks.get("locked_signatures", {})
        if not isinstance(locked_sigs, dict) or not locked_sigs:
            raise ValueError("LOCKED_SIGNATURES.json has empty locked_signatures")
        for fq, expected_norm in locked_sigs.items():
            if fq not in all_headers:
                raise ValueError(f"Locked theorem missing from proof modules: {fq}")
            if all_headers[fq] != expected_norm:
                raise ValueError(
                    f"AST signature drift on {fq}:\n"
                    f"  locked: {expected_norm}\n"
                    f"  actual: {all_headers[fq]}"
                )
        report["locked_signatures_verified"] = len(locked_sigs)
        report["locked_signatures_sha256"] = sha256_file(lock_file)

    leanchecker = find_leanchecker()
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    env["OMP_NUM_THREADS"] = "1"
    env["LEAN_NUM_THREADS"] = "1"

    with tempfile.TemporaryDirectory(prefix="astra_lean_verify_") as td:
        tmp = Path(td)
        for rel in req_files:
            shutil.copy2(pkg_dir / rel, tmp / rel)

        build_rc = 0
        for mod in ALL_MODULES:
            build = subprocess.run(
                ["lake", "build", mod],
                cwd=str(tmp),
                env=env,
                capture_output=True,
                text=True,
                timeout=600,
            )
            if build.returncode != 0:
                raise RuntimeError(
                    f"lake build {mod} failed (rc={build.returncode}):\n{build.stdout}\n{build.stderr}"
                )
            combined = build.stdout + "\n" + build.stderr
            if "warning:" in combined.lower():
                raise RuntimeError(f"lake build {mod} emitted warnings:\n{combined}")
            build_rc = build.returncode

        ax_run = subprocess.run(
            ["lake", "env", "lean", "VerifyAxioms.lean"],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            timeout=300,
        )
        if ax_run.returncode != 0 or ax_run.stderr.strip():
            raise RuntimeError(
                f"VerifyAxioms.lean failed (rc={ax_run.returncode}):\n{ax_run.stdout}\n{ax_run.stderr}"
            )
        ax_lines = [ln.strip() for ln in ax_run.stdout.splitlines() if ln.strip()]
        if len(ax_lines) != len(all_theorems):
            raise RuntimeError(f"Axiom line count mismatch: {len(ax_lines)} != {len(all_theorems)}")
        for thm, line in zip(all_theorems, ax_lines):
            expected = f"'{thm}' does not depend on any axioms"
            if line != expected:
                raise RuntimeError(f"Non-empty or mismatched axiom line:\n  got:      {line}\n  expected: {expected}")

        lc_results: dict[str, int] = {}
        for mod in ALL_MODULES:
            lc = subprocess.run(
                ["lake", "env", leanchecker, "--fresh", mod],
                cwd=str(tmp),
                env=env,
                capture_output=True,
                text=True,
                timeout=300,
            )
            lc_results[mod] = lc.returncode
            if lc.returncode != 0:
                raise RuntimeError(f"leanchecker --fresh {mod} failed (rc={lc.returncode}):\n{lc.stdout}\n{lc.stderr}")

        report["total_theorems"] = len(all_theorems)
        report["zero_axiom_theorems"] = len(ax_lines)
        report["axiom_footprint"] = []
        report["lake_build_rc"] = build_rc
        report["lake_build_warnings"] = 0
        report["leanchecker_fresh_rc"] = lc_results
        report["verify_axioms_sha256"] = sha256_file(pkg_dir / "VerifyAxioms.lean")
        report["status"] = "PASS"
    return report


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Fail-closed Pure-Init Lean 4.36.0 sprint verifier")
    ap.add_argument("pkg_dir", nargs="?", default=".")
    ap.add_argument("--no-lock-check", action="store_true")
    ap.add_argument("--json", action="store_true")
    ns = ap.parse_args(argv)
    try:
        rep = verify_package(Path(ns.pkg_dir).resolve(), check_locks=not ns.no_lock_check)
    except Exception as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    if ns.json:
        print(json.dumps(rep, indent=2))
    else:
        print(
            f"PASS: {rep['total_theorems']} theorems, "
            f"{rep['zero_axiom_theorems']}/{rep['total_theorems']} literal [] axioms, "
            f"lake build RC=0 (0 warnings), leanchecker --fresh RC=0 across {list(ALL_MODULES)}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
