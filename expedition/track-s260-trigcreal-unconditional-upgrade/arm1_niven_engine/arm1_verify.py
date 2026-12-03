#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Track S260 / EXP-Q128 — Arm 1 Verification & Rederivation Harness.

Verifies all six Arm 1 kill gates (KG_1_1 .. KG_1_6) for the pure-Init Lean 4.36.0
TrigCReal universal Niven & algebraic-cosine engine:
  - Locked read-only anchor SHA-256 verification (PREREG_Q128.md,
    SOURCE_ANCHOR_MANIFEST.json, all 6 S259 Arm C .lean files, all 6 S250 .lean files).
  - Pure-Init Lean package hygiene (0 Mathlib, 0 [[require]], packages: [],
    0 sorry/admit/axiom/set_option/opaque/unsafe/native_decide).
  - Isolated /tmp/s260_arm1_build/ `lake build` and live `lake env lean VerifyAxioms.lean`
    auditing 100% of public declarations (axioms strictly subset of {propext, Quot.sound}),
    with guaranteed staging cleanup and 0 `.lake/` directories in the workspace.
  - Independent exact Fraction and 80-digit Decimal cross-checks of Archimedes pi bracket,
    rational cosines, squared-rational cosines, quadratic-algebraic cosines (norm obstruction
    and Galois-conjugate escape), and all 11 exact rational-angle controls.
  - Domain-valid R5 controls hitting real validators (out-of-domain p/q rejection,
    rational-angle zero false positives, tampered anchor rejection, tampered axiom rejection).
  - Deterministic programmatic emission of STAGE1_VERDICT.json and STAGE1_REPORT.md,
    with strict byte-for-byte and strict-type `--check` rederivation.
"""

from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
from typing import Any

# Locked constants from PREREG_Q128.md & SOURCE_ANCHOR_MANIFEST.json
TRACK_ID = "Track S260"
EXPERIMENT_ID = "EXP-Q128"
ARM_ID = "arm1_niven_engine"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_PREREG_SHA256 = (
    "7245a56504751509faf072ede9d0a05e3dc3f26168ab9fa6e1cf0c63dea0aedf"
)
EXPECTED_MANIFEST_SHA256 = (
    "42967a52d68f819d8090f57747740a7943a60c5944f6dedeb3b8a92df3afb369"
)
EXPECTED_MANIFEST_SCHEMA = "aletheia_s260_source_anchor_manifest_v1"
PERMITTED_AXIOMS = frozenset({"propext", "Quot.sound"})
FORBIDDEN_AXIOMS = frozenset(
    {
        "Classical.choice",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.ofReduceNat",
        "Lean.trustCompiler",
    }
)
MAX_READ_BYTES = 16 * 1024 * 1024

LEAN_MODULES = (
    "TrigCReal/RatQ.lean",
    "TrigCReal/ConstructiveReal.lean",
    "TrigCReal/TrigSeries.lean",
    "TrigCReal/ChebyshevNiven.lean",
    "TrigCReal/SqrtCReal.lean",
    "TrigCReal/UniversalArccos.lean",
    "TrigCReal/AlgebraicBridge.lean",
    "TrigCReal/RationalControls.lean",
)

LEAN_PACKAGE_FILES = (
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
    "TrigCReal.lean",
    "VerifyAxioms.lean",
) + LEAN_MODULES

REQUIRED_KG_1_2_DECLS = (
    "TrigCReal.cosCReal_antitone_on_0_pi",
    "TrigCReal.cosCReal_strict_decrease_on_0_pi",
    "TrigCReal.arccosCReal",
    "TrigCReal.arccosCReal_nonneg",
    "TrigCReal.arccosCReal_le_pi",
    "TrigCReal.cosCReal_arccosCReal",
    "TrigCReal.arccosCReal_cosCReal",
    "TrigCReal.arccosCReal_one",
    "TrigCReal.arccosCReal_neg_one",
    "TrigCReal.arccosCReal_zero",
    "TrigCReal.arccosRat",
    "TrigCReal.arccosRat_bounds",
    "TrigCReal.arccosRatClosed",
    "TrigCReal.arccosRatClosed_bounds",
    "TrigCReal.arccosSqRat",
    "TrigCReal.arccosSqRat_bounds",
    "TrigCReal.IsRealPiRational",
    "TrigCReal.cos_rat_irrational_over_pi",
    "TrigCReal.cos_rat_irrational_over_pi_unfolded",
    "TrigCReal.arccosRat_irrational_over_pi",
    "TrigCReal.cos_sq_rat_irrational_over_pi",
    "TrigCReal.arccosSqRat_irrational_over_pi",
)

REQUIRED_KG_1_3_DECLS = (
    "TrigCReal.sqrtOfCReal",
    "TrigCReal.sqrtOfCReal_nonneg",
    "TrigCReal.sqrtOfCReal_sq",
    "TrigCReal.sqrtCReal",
    "TrigCReal.sqrtCReal_nonneg",
    "TrigCReal.sqrtCReal_sq",
    "TrigCReal.sqrt2CReal",
    "TrigCReal.sqrt3CReal",
    "TrigCReal.sqrt5CReal",
    "TrigCReal.phiCReal",
    "TrigCReal.phiCReal_sq",
    "TrigCReal.NotSquareInt",
    "TrigCReal.notSquareInt_two",
    "TrigCReal.notSquareInt_three",
    "TrigCReal.notSquareInt_five",
    "TrigCReal.embedZSqrtD",
    "TrigCReal.embedZSqrtD_injective",
    "TrigCReal.embedZSqrt2",
    "TrigCReal.embedZSqrt2_injective",
    "TrigCReal.embedZSqrt3",
    "TrigCReal.embedZSqrt3_injective",
    "TrigCReal.embedZPhi",
    "TrigCReal.embedZPhi_injective",
    "TrigCReal.embedZPhiSqrt2",
    "TrigCReal.embedZPhiSqrt2_injective",
    "TrigCReal.isRealPiRational_implies_chebHomRing",
    "TrigCReal.isRealPiRational_sq_implies_chebHomRing",
    "TrigCReal.isRealPiRational_recip_implies_chebHomRing",
    "TrigCReal.isRealPiRational_implies_evalClearedPolyRing_zero",
    "TrigCReal.quad_cos_irrational_of_norm_obstruction",
    "TrigCReal.quad_cos_irrational_of_galois_escape",
    "TrigCReal.quad_cos_irrational_over_pi",
    "TrigCReal.quad_cos_sq_irrational_over_pi",
    "TrigCReal.zPhi_cos_irrational_of_norm_obstruction",
    "TrigCReal.zPhi_sq_cos_irrational_of_norm_obstruction",
    "TrigCReal.zPhi_cos_irrational_of_galois_escape",
    "TrigCReal.archimedes_piHalf_bracket",
    "TrigCReal.archimedes_piCReal_bracket",
)

REQUIRED_KG_1_4_DECLS = (
    "TrigCReal.piDiv",
    "TrigCReal.piDiv_isRealPiRational",
    "TrigCReal.control_cos_zero",
    "TrigCReal.control_cos_pi",
    "TrigCReal.control_cos_pi_div_2",
    "TrigCReal.control_cos_pi_div_3",
    "TrigCReal.control_cos_two_pi_div_3",
    "TrigCReal.control_cos_pi_div_4",
    "TrigCReal.control_cos_pi_div_6",
    "TrigCReal.control_cos_pi_div_5",
    "TrigCReal.control_four_cos_sq_pi_div_10",
    "TrigCReal.control_four_cos_sq_pi_div_8",
    "TrigCReal.control_four_cos_sq_pi_div_12",
    "TrigCReal.all_eleven_rational_controls",
)

WEIGHT_EXTENSIONS = frozenset(
    {
        ".pt",
        ".pth",
        ".bin",
        ".safetensors",
        ".gguf",
        ".onnx",
        ".ckpt",
        ".h5",
        ".npy",
        ".npz",
        ".pkl",
        ".pickle",
        ".joblib",
    }
)

# Non-self-matching hygiene needles
NEEDLE_HOME_PREFIX = "".join(["/", "h", "o", "m", "e", "/"])
FORBIDDEN_LEAN_PATTERNS = (
    ("mathlib_import", re.compile(r"^\s*import\s+(Mathlib|Batteries|Aesop)\b", re.M)),
    ("sorry_token", re.compile(r"\b(sorry|admit)\b")),
    ("axiom_decl", re.compile(r"^\s*axiom\s+", re.M)),
    ("set_option", re.compile(r"^\s*set_option\s+", re.M)),
    ("opaque_decl", re.compile(r"^\s*(?:private\s+|protected\s+)?opaque\s+", re.M)),
    ("unsafe_decl", re.compile(r"^\s*(?:private\s+|protected\s+)?unsafe\s+", re.M)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("extern_attr", re.compile(r"@\[[^\]]*\b(extern|implemented_by)\b")),
)


class VerificationError(RuntimeError):
    """Fail-closed verification exception."""


def _read_bytes_safe(path: Path, max_bytes: int = MAX_READ_BYTES) -> bytes:
    """Safely read a regular, non-symlink file with bounded size."""
    flags = os.O_RDONLY
    for flag_name in ("O_NOFOLLOW", "O_NONBLOCK", "O_CLOEXEC"):
        flags |= getattr(os, flag_name, 0)
    try:
        fd = os.open(os.fspath(path), flags)
    except OSError as exc:
        raise VerificationError(f"Failed to open regular file {path.name}: {exc}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise VerificationError(f"Non-regular file rejected: {path.name}")
        if st.st_size > max_bytes:
            raise VerificationError(
                f"File {path.name} exceeds max read cap ({st.st_size} > {max_bytes})"
            )
        chunks: list[bytes] = []
        total = 0
        while True:
            data = os.read(fd, 65536)
            if not data:
                break
            total += len(data)
            if total > max_bytes:
                raise VerificationError(f"File {path.name} exceeded read cap during read")
            chunks.append(data)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _read_text_safe(path: Path, max_bytes: int = MAX_READ_BYTES) -> str:
    raw = _read_bytes_safe(path, max_bytes=max_bytes)
    if b"\r\n" in raw:
        raise VerificationError(f"CRLF line endings detected in {path.name}")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerificationError(f"Invalid UTF-8 in {path.name}: {exc}") from exc


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    return _sha256_bytes(_read_bytes_safe(path))


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise VerificationError(f"Duplicate JSON key rejected: {key}")
        out[key] = val
    return out


def _reject_non_finite(token: str) -> Any:
    raise VerificationError(f"Non-finite JSON constant rejected: {token}")


def _load_json_strict(path: Path) -> Any:
    text = _read_text_safe(path)
    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_duplicate_keys,
            parse_constant=_reject_non_finite,
        )
    except json.JSONDecodeError as exc:
        raise VerificationError(f"Invalid JSON in {path.name}: {exc}") from exc


def _canonical_json_bytes(obj: Any) -> bytes:
    rendered = (
        json.dumps(
            obj,
            indent=2,
            sort_keys=True,
            allow_nan=False,
            ensure_ascii=False,
        )
        + "\n"
    )
    return rendered.encode("utf-8")


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if a.keys() != b.keys():
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    return bool(a == b)


def _resolve_under_root(root: Path, rel_path: str) -> Path:
    if os.path.isabs(rel_path):
        raise VerificationError(f"Absolute relative path rejected: {rel_path}")
    candidate = (root / rel_path).resolve()
    root_resolved = root.resolve()
    try:
        candidate.relative_to(root_resolved)
    except ValueError as exc:
        raise VerificationError(f"Path traversal rejected: {rel_path}") from exc
    cur = root_resolved
    for part in Path(rel_path).parts:
        cur = cur / part
        if cur.is_symlink():
            raise VerificationError(f"Symlink rejected along path: {rel_path}")
    return candidate


def verify_anchor_table(
    expedition_root: Path,
    entries: list[dict[str, Any]],
) -> dict[str, Any]:
    """Real anchor verifier: validates exact on-disk SHA-256 and byte length for each entry."""
    mismatches: list[dict[str, Any]] = []
    verified_count = 0
    for item in entries:
        rel_path = item.get("rel_path")
        expected_sha = item.get("expected_sha256")
        expected_bytes = item.get("expected_bytes")
        if not isinstance(rel_path, str) or not isinstance(expected_sha, str):
            mismatches.append({"rel_path": str(rel_path), "reason": "malformed_entry"})
            continue
        try:
            full_path = _resolve_under_root(expedition_root, rel_path)
            raw = _read_bytes_safe(full_path)
            actual_sha = _sha256_bytes(raw)
            actual_bytes = len(raw)
        except VerificationError as exc:
            mismatches.append({"rel_path": rel_path, "reason": str(exc)})
            continue
        if actual_sha != expected_sha:
            mismatches.append(
                {
                    "rel_path": rel_path,
                    "reason": "sha256_mismatch",
                    "expected_sha256": expected_sha,
                    "actual_sha256": actual_sha,
                }
            )
            continue
        if expected_bytes is not None and (
            type(expected_bytes) is not int or actual_bytes != expected_bytes
        ):
            mismatches.append(
                {
                    "rel_path": rel_path,
                    "reason": "byte_length_mismatch",
                    "expected_bytes": expected_bytes,
                    "actual_bytes": actual_bytes,
                }
            )
            continue
        verified_count += 1
    return {
        "passed": len(mismatches) == 0 and verified_count == len(entries),
        "total_entries": len(entries),
        "verified_entries": verified_count,
        "mismatches": mismatches,
    }


def extract_public_lean_decls(source_text: str) -> list[str]:
    """Extract all public theorem/def/abbrev/lemma full names respecting namespaces."""
    ns_re = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)")
    end_re = re.compile(r"^end(?:\s+([A-Za-z0-9_.]+))?\s*$")
    decl_re = re.compile(
        r"^(?:protected\s+)?(theorem|def|abbrev|lemma)\s+([A-Za-z0-9_.]+)"
    )
    ns_stack: list[str] = []
    decls: list[str] = []
    in_block_comment = False
    for line in source_text.splitlines():
        if in_block_comment:
            if "-/" in line:
                in_block_comment = False
            continue
        stripped = line.strip()
        if stripped.startswith("/-"):
            if "-/" not in stripped[2:]:
                in_block_comment = True
            continue
        if stripped.startswith("--"):
            continue
        m_ns = ns_re.match(line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = end_re.match(line)
        if m_end and ns_stack:
            name = m_end.group(1)
            if name is None or ns_stack[-1] == name:
                ns_stack.pop()
            continue
        m_decl = decl_re.match(line)
        if m_decl:
            dname = m_decl.group(2)
            full = ".".join(ns_stack + [dname]) if ns_stack else dname
            decls.append(full)
    return decls


def parse_verify_axioms_decls(verify_text: str) -> list[str]:
    """Extract every `#print axioms <decl>` entry from VerifyAxioms.lean."""
    out: list[str] = []
    pat = re.compile(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$")
    for line in verify_text.splitlines():
        m = pat.match(line.strip())
        if m:
            out.append(m.group(1))
    return out


def parse_axiom_audit_output(
    stdout_text: str, expected_decls: list[str]
) -> dict[str, Any]:
    """Real fail-closed parser for live `lake env lean VerifyAxioms.lean` stdout."""
    re_none = re.compile(r"^'([^']+)' does not depend on any axioms$")
    re_some = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$")
    seen_decls: list[str] = []
    seen_set: set[str] = set()
    duplicate_decls: list[str] = []
    unparsed_lines: list[str] = []
    forbidden_hits: list[dict[str, str]] = []
    unexpected_axioms: list[dict[str, str]] = []
    unique_axioms: set[str] = set()
    zero_axiom_count = 0

    for raw_line in stdout_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_none = re_none.match(line)
        if m_none:
            decl = m_none.group(1)
            if decl in seen_set:
                duplicate_decls.append(decl)
            seen_set.add(decl)
            seen_decls.append(decl)
            zero_axiom_count += 1
            continue
        m_some = re_some.match(line)
        if m_some:
            decl = m_some.group(1)
            if decl in seen_set:
                duplicate_decls.append(decl)
            seen_set.add(decl)
            seen_decls.append(decl)
            axioms = [a.strip() for a in m_some.group(2).split(",") if a.strip()]
            for ax in axioms:
                unique_axioms.add(ax)
                if ax in FORBIDDEN_AXIOMS:
                    forbidden_hits.append({"decl": decl, "axiom": ax})
                elif ax not in PERMITTED_AXIOMS:
                    unexpected_axioms.append({"decl": decl, "axiom": ax})
            continue
        unparsed_lines.append(line)

    expected_set = set(expected_decls)
    missing_decls = sorted(expected_set - seen_set)
    extra_decls = sorted(seen_set - expected_set)

    passed = (
        len(unparsed_lines) == 0
        and len(duplicate_decls) == 0
        and len(missing_decls) == 0
        and len(extra_decls) == 0
        and len(forbidden_hits) == 0
        and len(unexpected_axioms) == 0
        and len(seen_decls) == len(expected_decls)
        and len(expected_decls) > 0
    )
    return {
        "passed": passed,
        "expected_decl_count": len(expected_decls),
        "audited_decl_count": len(seen_decls),
        "zero_axiom_decl_count": zero_axiom_count,
        "unique_axioms": sorted(unique_axioms),
        "classical_choice_count": sum(
            1 for h in forbidden_hits if h["axiom"] == "Classical.choice"
        ),
        "sorry_ax_count": sum(1 for h in forbidden_hits if h["axiom"] == "sorryAx"),
        "of_reduce_bool_count": sum(
            1 for h in forbidden_hits if h["axiom"] == "Lean.ofReduceBool"
        ),
        "of_reduce_nat_count": sum(
            1 for h in forbidden_hits if h["axiom"] == "Lean.ofReduceNat"
        ),
        "trust_compiler_count": sum(
            1 for h in forbidden_hits if h["axiom"] == "Lean.trustCompiler"
        ),
        "forbidden_hits": forbidden_hits,
        "unexpected_axioms": unexpected_axioms,
        "missing_decls": missing_decls,
        "extra_decls": extra_decls,
        "duplicate_decls": duplicate_decls,
        "unparsed_lines": unparsed_lines,
    }


def _find_lake_executable() -> Path:
    found = shutil.which("lake")
    if found:
        return Path(found)
    home = Path.home()
    for rel in (".local/bin/lake", ".elan/bin/lake"):
        cand = home / rel
        if cand.is_file() and os.access(cand, os.X_OK):
            return cand
    raise VerificationError("Unable to locate executable `lake` binary")


def verify_lean_engine(
    arm1_root: Path, track_root: Path
) -> dict[str, Any]:
    """Verify pure-Init package hygiene, isolated build, and live axiom audit."""
    lean_dir = arm1_root / "Lean"
    if not lean_dir.is_dir():
        raise VerificationError("Missing arm1_niven_engine/Lean directory")

    # 1. Toolchain, lakefile.toml, lake-manifest.json checks
    toolchain = _read_text_safe(lean_dir / "lean-toolchain").strip()
    if toolchain != EXPECTED_TOOLCHAIN:
        raise VerificationError(
            f"Unexpected lean-toolchain: {toolchain!r} != {EXPECTED_TOOLCHAIN!r}"
        )
    lakefile_data = tomllib.loads(_read_text_safe(lean_dir / "lakefile.toml"))
    lean_libs = lakefile_data.get("lean_lib")
    lakefile_ok = (
        lakefile_data.get("name") == "TrigCReal"
        and "require" not in lakefile_data
        and isinstance(lean_libs, list)
        and len(lean_libs) == 1
        and isinstance(lean_libs[0], dict)
        and lean_libs[0].get("name") == "TrigCReal"
    )
    if not lakefile_ok:
        raise VerificationError("lakefile.toml failed pure-Init TrigCReal schema check")

    manifest_data = _load_json_strict(lean_dir / "lake-manifest.json")
    if not isinstance(manifest_data, dict) or manifest_data.get("packages") != []:
        raise VerificationError("lake-manifest.json must have empty packages: []")

    # 2. Static source scan + exact SHA-256 inventory + public decl extraction
    file_hashes: dict[str, dict[str, Any]] = {}
    module_decl_counts: dict[str, int] = {}
    all_public_decls: list[str] = []
    forbidden_syntax_hits: list[dict[str, str]] = []

    for rel in LEAN_PACKAGE_FILES:
        fpath = _resolve_under_root(lean_dir, rel)
        raw = _read_bytes_safe(fpath)
        text = _read_text_safe(fpath)
        file_hashes[rel] = {
            "sha256": _sha256_bytes(raw),
            "bytes": len(raw),
            "lines": len(text.splitlines()),
        }
        if rel.endswith(".lean"):
            for pat_name, pat in FORBIDDEN_LEAN_PATTERNS:
                if pat.search(text):
                    forbidden_syntax_hits.append({"file": rel, "pattern": pat_name})
        if rel in LEAN_MODULES:
            decls = extract_public_lean_decls(text)
            module_decl_counts[rel] = len(decls)
            all_public_decls.extend(decls)

    verify_text = _read_text_safe(lean_dir / "VerifyAxioms.lean")
    verify_decls = parse_verify_axioms_decls(verify_text)
    decl_coverage_exact = (
        len(verify_decls) == len(all_public_decls)
        and set(verify_decls) == set(all_public_decls)
        and len(set(verify_decls)) == len(verify_decls)
    )

    audited_set = set(verify_decls)
    missing_kg_1_2 = [d for d in REQUIRED_KG_1_2_DECLS if d not in audited_set]
    missing_kg_1_3 = [d for d in REQUIRED_KG_1_3_DECLS if d not in audited_set]
    missing_kg_1_4 = [d for d in REQUIRED_KG_1_4_DECLS if d not in audited_set]

    # 3. Isolated /tmp/s260_arm1_build/ compile + live VerifyAxioms.lean
    lake_bin = _find_lake_executable()
    stage_dir = Path(tempfile.gettempdir()) / "s260_arm1_build"
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    lake_parent = os.fspath(lake_bin.parent)
    env["PATH"] = f"{lake_parent}:{env.get('PATH', '')}"

    if stage_dir.exists():
        shutil.rmtree(stage_dir)

    build_rc = -1
    build_stderr = ""
    build_has_warning_or_error = True
    axiom_rc = -1
    axiom_stderr = ""
    axiom_report: dict[str, Any] = {"passed": False}

    try:
        shutil.copytree(lean_dir, stage_dir, symlinks=False)
        proc_build = subprocess.run(
            [os.fspath(lake_bin), "build"],
            cwd=os.fspath(stage_dir),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        build_rc = proc_build.returncode
        build_stderr = proc_build.stderr.strip()
        combined_build = proc_build.stdout + "\n" + proc_build.stderr
        build_has_warning_or_error = bool(
            re.search(r"(?:^|\n)(?:warning|error):", combined_build)
        )

        if build_rc == 0:
            proc_ax = subprocess.run(
                [os.fspath(lake_bin), "env", "lean", "VerifyAxioms.lean"],
                cwd=os.fspath(stage_dir),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            axiom_rc = proc_ax.returncode
            axiom_stderr = proc_ax.stderr.strip()
            axiom_report = parse_axiom_audit_output(proc_ax.stdout, all_public_decls)
    finally:
        if stage_dir.exists():
            shutil.rmtree(stage_dir)

    # Confirm zero .lake directories inside track root and staging cleaned up
    lake_dirs_in_track = [
        os.fspath(p.relative_to(track_root))
        for p in track_root.rglob(".lake")
        if p.is_dir()
    ]
    stage_cleaned = not stage_dir.exists()

    passed_kg_1_1 = (
        lakefile_ok
        and len(forbidden_syntax_hits) == 0
        and decl_coverage_exact
        and build_rc == 0
        and not build_has_warning_or_error
        and axiom_rc == 0
        and axiom_stderr == ""
        and bool(axiom_report.get("passed"))
        and len(lake_dirs_in_track) == 0
        and stage_cleaned
    )

    return {
        "passed_kg_1_1": passed_kg_1_1,
        "toolchain": toolchain,
        "lakefile_packages_zero": True,
        "forbidden_syntax_hits": forbidden_syntax_hits,
        "decl_coverage_exact": decl_coverage_exact,
        "public_decl_count": len(all_public_decls),
        "verify_axioms_decl_count": len(verify_decls),
        "module_decl_counts": module_decl_counts,
        "build_returncode": build_rc,
        "build_stderr_empty": build_stderr == "",
        "build_zero_warnings": not build_has_warning_or_error,
        "axiom_returncode": axiom_rc,
        "axiom_stderr_empty": axiom_stderr == "",
        "axiom_audit": axiom_report,
        "lake_dirs_in_track_count": len(lake_dirs_in_track),
        "stage_dir_cleaned": stage_cleaned,
        "missing_required_decls": {
            "KG_1_2": missing_kg_1_2,
            "KG_1_3": missing_kg_1_3,
            "KG_1_4": missing_kg_1_4,
        },
        "file_hashes": file_hashes,
    }


# ---------------------------------------------------------------------------
# Independent Exact Fraction / 80-Digit Decimal Oracle & Real Classifiers
# ---------------------------------------------------------------------------

def validate_arccos_rat_input(p: int, q: int) -> dict[str, Any]:
    """Real domain validator for open-interval `arccosRat p q` (`q > 0` and `-q < p < q`)."""
    if type(p) is not int or type(q) is not int:
        return {"ok": False, "reason": "non_integer_input"}
    if q <= 0:
        return {"ok": False, "reason": "non_positive_denominator"}
    if p <= -q or p >= q:
        return {"ok": False, "reason": "out_of_open_unit_interval"}
    return {"ok": True, "reason": "valid_open_interval_rational"}


def classify_cos_rat(p: int, q: int) -> dict[str, Any]:
    """Real Niven classifier for `cos(theta) = p / q` (`q > 0`, `|p| <= q`)."""
    if type(p) is not int or type(q) is not int or q <= 0:
        return {"ok": False, "classification": "INVALID_DOMAIN", "reason": "bad_denominator"}
    if abs(p) > q:
        return {"ok": False, "classification": "INVALID_DOMAIN", "reason": "abs_gt_one"}
    frac = Fraction(p, q)
    if frac in (
        Fraction(-1, 1),
        Fraction(-1, 2),
        Fraction(0, 1),
        Fraction(1, 2),
        Fraction(1, 1),
    ):
        return {
            "ok": True,
            "classification": "RATIONAL_OVER_PI",
            "two_cos_integral": True,
            "reduced": f"{frac.numerator}/{frac.denominator}",
        }
    return {
        "ok": True,
        "classification": "IRRATIONAL_OVER_PI",
        "two_cos_integral": False,
        "reduced": f"{frac.numerator}/{frac.denominator}",
    }


def classify_cos_sq_rat(p: int, q: int) -> dict[str, Any]:
    """Real Niven classifier for `4 cos^2(theta) = p / q` (`q > 0`, `0 <= p <= 4q`)."""
    if type(p) is not int or type(q) is not int or q <= 0:
        return {"ok": False, "classification": "INVALID_DOMAIN", "reason": "bad_denominator"}
    if p < 0 or p > 4 * q:
        return {"ok": False, "classification": "INVALID_DOMAIN", "reason": "out_of_0_4"}
    frac = Fraction(p, q)
    if frac in (
        Fraction(0, 1),
        Fraction(1, 1),
        Fraction(2, 1),
        Fraction(3, 1),
        Fraction(4, 1),
    ):
        return {
            "ok": True,
            "classification": "RATIONAL_OVER_PI",
            "reduced": f"{frac.numerator}/{frac.denominator}",
        }
    return {
        "ok": True,
        "classification": "IRRATIONAL_OVER_PI",
        "reduced": f"{frac.numerator}/{frac.denominator}",
    }


def classify_quad_cos(d: int, a: int, b: int, q: int) -> dict[str, Any]:
    """
    Real quadratic-cosine criterion classifier for `q * (2 cos theta) = a + b sqrt(d)`
    (`q > 0`, non-square `d > 1`).
    Checks (1) norm obstruction (some prime/factor `g >= 2` of `q` coprime to `a^2 - d*b^2`),
    (2) Galois-conjugate escape (`|a - b sqrt(d)| > 2q`), and
    (3) known rational quadratic values (`2 cos = ±sqrt(2), ±sqrt(3), ±phi, ±1/phi`).
    """
    if q <= 0 or d <= 1:
        return {"ok": False, "classification": "INVALID_DOMAIN"}
    norm_val = a * a - d * b * b
    g_common = math.gcd(q, abs(norm_val))
    # Largest divisor of q coprime to norm_val via removing common prime factors
    q_rem = q
    while True:
        g = math.gcd(q_rem, abs(norm_val))
        if g <= 1:
            break
        q_rem //= g
    norm_obstruction = q_rem >= 2 and math.gcd(q_rem, abs(norm_val)) == 1

    # Exact integer test for |a - b sqrt(d)| > 2q
    def _gt_2q(aa: int, bb: int, qq: int) -> bool:
        if bb >= 0:
            return aa > 2 * qq and d * bb * bb < (aa - 2 * qq) ** 2
        return aa >= 2 * qq or (2 * qq - aa) ** 2 < d * bb * bb

    galois_pos = _gt_2q(a, b, q)
    galois_neg = _gt_2q(-a, -b, q)
    galois_escape = galois_pos or galois_neg

    if norm_obstruction or galois_escape:
        return {
            "ok": True,
            "classification": "IRRATIONAL_OVER_PI",
            "norm": norm_val,
            "norm_obstruction_divisor": q_rem if norm_obstruction else 1,
            "galois_escape": galois_escape,
        }

    # Check exact cyclotomic quadratic values for 2 cos(theta) = (a + b sqrt(d)) / q
    # Known degree-2 values of 2 cos(r pi): ±sqrt(2), ±sqrt(3), (±1 ± sqrt(5))/2
    known_rational = False
    if d == 2 and a == 0 and abs(b) == q:
        known_rational = True
    elif d == 3 and a == 0 and abs(b) == q:
        known_rational = True
    elif d == 5 and abs(2 * a) == q and abs(2 * b) == q:
        known_rational = True
    elif b == 0 and (a % q == 0) and abs(a // q) <= 2:
        known_rational = True

    return {
        "ok": True,
        "classification": "RATIONAL_OVER_PI" if known_rational else "UNDECIDED_CYCLOTOMIC_OR_HIGHER",
        "norm": norm_val,
        "norm_obstruction_divisor": 1,
        "galois_escape": False,
        "gcd_q_norm": g_common,
    }


def classify_zphi_cos(a: int, b: int, q: int) -> dict[str, Any]:
    """
    Real maximal-order Z[phi] cosine criterion matching
    `zPhi_cos_irrational_of_norm_obstruction` and `zPhi_cos_irrational_of_galois_escape`
    for `q * (2 cos theta) = a + b * phi` (`q > 0`).
    """
    if q <= 0:
        return {"ok": False, "classification": "INVALID_DOMAIN"}
    norm_val = a * a + a * b - b * b
    q_rem = q
    while True:
        g = math.gcd(q_rem, abs(norm_val))
        if g <= 1:
            break
        q_rem //= g
    norm_obstruction = q_rem >= 2 and math.gcd(q_rem, abs(norm_val)) == 1

    # Galois conjugate: ((2a + b) - b sqrt(5)) / (2q) outside [-2, 2]
    aa = 2 * a + b
    qq = 2 * q

    def _gt_2qq(x: int, y: int, den: int) -> bool:
        if y >= 0:
            return x > 2 * den and 5 * y * y < (x - 2 * den) ** 2
        return x >= 2 * den or (2 * den - x) ** 2 < 5 * y * y

    galois_escape = _gt_2qq(aa, b, qq) or _gt_2qq(-aa, -b, qq)

    if norm_obstruction or galois_escape:
        return {
            "ok": True,
            "classification": "IRRATIONAL_OVER_PI",
            "norm": norm_val,
            "norm_obstruction_divisor": q_rem if norm_obstruction else 1,
            "galois_escape": galois_escape,
        }

    known_rational = (
        (b == 0 and a % q == 0 and abs(a // q) <= 2)
        or (a == 0 and abs(b) == q)
        or (abs(a) == q and a == -b)
    )
    return {
        "ok": True,
        "classification": "RATIONAL_OVER_PI" if known_rational else "UNDECIDED_CYCLOTOMIC_OR_HIGHER",
        "norm": norm_val,
        "norm_obstruction_divisor": 1,
        "galois_escape": False,
    }


def _dec_atan_inv(m: int, prec: int = 100) -> Decimal:
    """Exact Decimal arctan(1/m) via alternating Taylor series."""
    with localcontext() as ctx:
        ctx.prec = prec + 12
        inv_m = Decimal(1) / Decimal(m)
        inv_m2 = inv_m * inv_m
        term = inv_m
        total = term
        k = 1
        eps = Decimal(10) ** (-(prec + 6))
        while True:
            term = -term * inv_m2
            addend = term / Decimal(2 * k + 1)
            total += addend
            if abs(addend) < eps:
                break
            k += 1
        return +total


def _dec_pi(prec: int = 100) -> Decimal:
    """Machin formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    with localcontext() as ctx:
        ctx.prec = prec + 12
        val = Decimal(16) * _dec_atan_inv(5, prec) - Decimal(4) * _dec_atan_inv(239, prec)
        return +val


def _dec_cos_sin(x: Decimal, prec: int = 100) -> tuple[Decimal, Decimal]:
    """Compute (cos x, sin x) to `prec` decimal digits via exact Taylor series."""
    with localcontext() as ctx:
        ctx.prec = prec + 12
        x2 = x * x
        eps = Decimal(10) ** (-(prec + 6))
        # cos
        c_term = Decimal(1)
        c_sum = c_term
        k = 1
        while True:
            c_term = -c_term * x2 / Decimal((2 * k - 1) * (2 * k))
            c_sum += c_term
            if abs(c_term) < eps:
                break
            k += 1
        # sin
        s_term = x
        s_sum = s_term
        k = 1
        while True:
            s_term = -s_term * x2 / Decimal((2 * k) * (2 * k + 1))
            s_sum += s_term
            if abs(s_term) < eps:
                break
            k += 1
        return (+c_sum, +s_sum)


def _dec_arccos(target: Decimal, pi_val: Decimal, prec: int = 90) -> Decimal:
    """High-precision Decimal arccos(target) on [-1, 1] via bisection + Newton."""
    with localcontext() as ctx:
        ctx.prec = prec + 12
        if target == Decimal(1):
            return Decimal(0)
        if target == Decimal(-1):
            return +pi_val
        if target == Decimal(0):
            return +(pi_val / Decimal(2))
        lo = Decimal(0)
        hi = pi_val
        for _ in range(30):
            mid = (lo + hi) / Decimal(2)
            c_mid, _ = _dec_cos_sin(mid, prec=30)
            if c_mid > target:
                lo = mid
            else:
                hi = mid
        theta = (lo + hi) / Decimal(2)
        eps = Decimal(10) ** (-(prec + 2))
        for _ in range(25):
            c_t, s_t = _dec_cos_sin(theta, prec=prec)
            diff = c_t - target
            if abs(diff) < eps:
                break
            theta = theta + diff / s_t
        return +theta


def _cos_partial_fraction(x: Fraction, n_terms: int) -> Fraction:
    """Exact Fraction evaluation matching TrigCReal.cosPartialQ x n_terms."""
    total = Fraction(0, 1)
    fact = 1
    x_pow = Fraction(1, 1)
    for k in range(n_terms):
        if k > 0:
            fact *= k
            x_pow *= x
        rem = k % 4
        if rem == 0:
            total += x_pow / fact
        elif rem == 2:
            total -= x_pow / fact
    return total


def run_exact_oracle_checks() -> dict[str, Any]:
    """Independent exact Fraction and 80-digit Decimal verification of Arm 1 results."""
    with localcontext() as ctx:
        ctx.prec = 100
        pi_dec = _dec_pi(prec=90)
        sqrt2_dec = Decimal(2).sqrt()
        sqrt3_dec = Decimal(3).sqrt()
        sqrt5_dec = Decimal(5).sqrt()
        phi_dec = (Decimal(1) + sqrt5_dec) / Decimal(2)
        tol = Decimal(10) ** (-65)

        # 1. Archimedes pi bracket & exact Fraction Taylor witnesses
        arch_low = Decimal(223) / Decimal(71)
        arch_high = Decimal(22) / Decimal(7)
        arch_bracket_ok = arch_low < pi_dec < arch_high
        cos_223_142_p12 = _cos_partial_fraction(Fraction(223, 142), 12)
        cos_11_7_p10 = _cos_partial_fraction(Fraction(11, 7), 10)
        arch_taylor_ok = cos_223_142_p12 > 0 and cos_11_7_p10 < 0

        # 2. Universal rational cosine samples
        rat_samples_spec = [(1, 3), (3, 5), (-2, 7), (5, 11), (-3, 4), (7, 13)]
        rat_samples_out: list[dict[str, Any]] = []
        rat_all_ok = True
        for p, q in rat_samples_spec:
            v = validate_arccos_rat_input(p, q)
            cl = classify_cos_rat(p, q)
            target = Decimal(p) / Decimal(q)
            theta = _dec_arccos(target, pi_dec, prec=80)
            c_th, _ = _dec_cos_sin(theta, prec=80)
            resid = abs(c_th - target)
            ok = (
                v["ok"]
                and cl["ok"]
                and cl["classification"] == "IRRATIONAL_OVER_PI"
                and Decimal(0) < theta < pi_dec
                and resid < tol
            )
            if not ok:
                rat_all_ok = False
            rat_samples_out.append(
                {
                    "p": p,
                    "q": q,
                    "classification": cl["classification"],
                    "theta_over_pi_20d": f"{(theta / pi_dec):.20f}",
                    "cos_residual_lt_1e_65": bool(resid < tol),
                    "passed": ok,
                }
            )

        # 3. Squared rational cosine samples (4 cos^2 theta = p/q)
        sq_samples_spec = [(8, 3), (8, 5), (8, 7), (1, 3), (5, 4)]
        sq_samples_out: list[dict[str, Any]] = []
        sq_all_ok = True
        for p, q in sq_samples_spec:
            cl = classify_cos_sq_rat(p, q)
            rhs = Decimal(p) / Decimal(q)
            c_val = (rhs / Decimal(4)).sqrt()
            theta = _dec_arccos(c_val, pi_dec, prec=80)
            c_th, _ = _dec_cos_sin(theta, prec=80)
            resid = abs(Decimal(4) * c_th * c_th - rhs)
            ok = (
                cl["ok"]
                and cl["classification"] == "IRRATIONAL_OVER_PI"
                and Decimal(0) < theta < pi_dec
                and resid < tol
            )
            if not ok:
                sq_all_ok = False
            sq_samples_out.append(
                {
                    "four_cos_sq": f"{p}/{q}",
                    "classification": cl["classification"],
                    "theta_over_pi_20d": f"{(theta / pi_dec):.20f}",
                    "four_cos_sq_residual_lt_1e_65": bool(resid < tol),
                    "passed": ok,
                }
            )

        # 4. Quadratic-algebraic cosine samples (Z[sqrt d] + maximal-order Z[phi])
        # Format: (label, ring, d, a, b, q, expected_mode)
        quad_spec = [
            ("F4_double_angle", "ZSqrtD", 2, -1, 2, 2, "norm_obstruction"),
            ("H3_double_angle", "ZSqrtD", 5, 0, 2, 3, "norm_obstruction"),
            ("V120_double_angle", "ZPhi", 5, -2, 3, 2, "zphi_norm_obstruction"),
            ("V600_double_angle", "ZPhi", 5, -1, 3, 2, "zphi_norm_obstruction"),
            ("monicDeg2Witness_galois_escape", "ZSqrtD", 2, -1, 1, 1, "galois_escape"),
        ]
        quad_out: list[dict[str, Any]] = []
        quad_all_ok = True
        for label, ring, d, a, b, q, mode in quad_spec:
            if ring == "ZPhi":
                cl = classify_zphi_cos(a, b, q)
                two_cos = (Decimal(a) + Decimal(b) * phi_dec) / Decimal(q)
                conj_val = (Decimal(a) + Decimal(b) * (Decimal(1) - phi_dec)) / Decimal(q)
            else:
                cl = classify_quad_cos(d, a, b, q)
                sd = Decimal(d).sqrt()
                two_cos = (Decimal(a) + Decimal(b) * sd) / Decimal(q)
                conj_val = (Decimal(a) - Decimal(b) * sd) / Decimal(q)
            psi = _dec_arccos(two_cos / Decimal(2), pi_dec, prec=80)
            c_psi, _ = _dec_cos_sin(psi, prec=80)
            resid = abs(Decimal(2) * c_psi - two_cos)
            mode_ok = (
                (cl["norm_obstruction_divisor"] >= 2)
                if mode in ("norm_obstruction", "zphi_norm_obstruction")
                else bool(cl["galois_escape"])
            )
            ok = (
                cl["ok"]
                and cl["classification"] == "IRRATIONAL_OVER_PI"
                and mode_ok
                and Decimal(0) < psi < pi_dec
                and resid < tol
            )
            if not ok:
                quad_all_ok = False
            quad_out.append(
                {
                    "label": label,
                    "ring": ring,
                    "d": d,
                    "a": a,
                    "b": b,
                    "q": q,
                    "expected_mode": mode,
                    "norm": cl["norm"],
                    "norm_obstruction_divisor": cl["norm_obstruction_divisor"],
                    "galois_escape": cl["galois_escape"],
                    "galois_conjugate_12d": f"{conj_val:.12f}",
                    "psi_over_pi_20d": f"{(psi / pi_dec):.20f}",
                    "residual_lt_1e_65": bool(resid < tol),
                    "passed": ok,
                }
            )

        # 5. All 11 exact R5 rational-angle controls to 65 decimal digits
        eleven_spec: list[tuple[str, Decimal, str, Decimal]] = [
            ("cos(0)=1", Decimal(0), "cos", Decimal(1)),
            ("cos(pi)=-1", pi_dec, "cos", Decimal(-1)),
            ("cos(pi/2)=0", pi_dec / Decimal(2), "cos", Decimal(0)),
            ("cos(pi/3)=1/2", pi_dec / Decimal(3), "cos", Decimal(1) / Decimal(2)),
            (
                "cos(2pi/3)=-1/2",
                Decimal(2) * pi_dec / Decimal(3),
                "cos",
                Decimal(-1) / Decimal(2),
            ),
            ("cos(pi/4)=sqrt2/2", pi_dec / Decimal(4), "cos", sqrt2_dec / Decimal(2)),
            ("cos(pi/6)=sqrt3/2", pi_dec / Decimal(6), "cos", sqrt3_dec / Decimal(2)),
            ("cos(pi/5)=phi/2", pi_dec / Decimal(5), "cos", phi_dec / Decimal(2)),
            (
                "4cos^2(pi/10)=2+phi",
                pi_dec / Decimal(10),
                "4cos2",
                Decimal(2) + phi_dec,
            ),
            (
                "4cos^2(pi/8)=2+sqrt2",
                pi_dec / Decimal(8),
                "4cos2",
                Decimal(2) + sqrt2_dec,
            ),
            (
                "4cos^2(pi/12)=2+sqrt3",
                pi_dec / Decimal(12),
                "4cos2",
                Decimal(2) + sqrt3_dec,
            ),
        ]
        eleven_out: list[dict[str, Any]] = []
        eleven_all_ok = True
        for name, ang, kind, expected_val in eleven_spec:
            c_ang, _ = _dec_cos_sin(ang, prec=80)
            lhs = c_ang if kind == "cos" else Decimal(4) * c_ang * c_ang
            resid = abs(lhs - expected_val)
            ok = resid < tol
            if not ok:
                eleven_all_ok = False
            eleven_out.append(
                {
                    "identity": name,
                    "residual_lt_1e_65": bool(ok),
                }
            )

        passed = (
            arch_bracket_ok
            and arch_taylor_ok
            and rat_all_ok
            and sq_all_ok
            and quad_all_ok
            and eleven_all_ok
        )
        return {
            "passed": passed,
            "decimal_precision_digits": 80,
            "archimedes_pi_bracket": {
                "passed": bool(arch_bracket_ok and arch_taylor_ok),
                "pi_30d": f"{pi_dec:.30f}",
                "lower_223_over_71_lt_pi": bool(arch_low < pi_dec),
                "pi_lt_upper_22_over_7": bool(pi_dec < arch_high),
                "cosPartialQ_223_142_12_positive": bool(cos_223_142_p12 > 0),
                "cosPartialQ_11_7_10_negative": bool(cos_11_7_p10 < 0),
            },
            "rational_cosine_samples": rat_samples_out,
            "squared_rational_cosine_samples": sq_samples_out,
            "quadratic_cosine_samples": quad_out,
            "eleven_rational_angle_decimal_checks": eleven_out,
        }


def run_r5_controls(
    expedition_root: Path,
    anchor_entries: list[dict[str, Any]],
) -> dict[str, Any]:
    """
    Domain-valid R5 positive and negative controls hitting the real validators
    (zero synthetic self-throws).
    """
    # Control A: Out-of-domain rational cosine rejection
    invalid_inputs = [
        (1, 1, "out_of_open_unit_interval"),
        (-1, 1, "out_of_open_unit_interval"),
        (3, 2, "out_of_open_unit_interval"),
        (-5, 3, "out_of_open_unit_interval"),
        (1, 0, "non_positive_denominator"),
    ]
    out_of_range_results = []
    ctrl_a_ok = True
    for p, q, expected_reason in invalid_inputs:
        res = validate_arccos_rat_input(p, q)
        ok = (res["ok"] is False) and (res["reason"] == expected_reason)
        if not ok:
            ctrl_a_ok = False
        out_of_range_results.append(
            {"p": p, "q": q, "rejected": not res["ok"], "reason": res["reason"], "passed": ok}
        )
    valid_probe = validate_arccos_rat_input(1, 3)
    if valid_probe["ok"] is not True:
        ctrl_a_ok = False

    # Control B: Zero false-positive irrationality across all exact rational controls
    rational_rat_cases = [(1, 1), (-1, 1), (0, 1), (1, 2), (-1, 2)]
    rational_sq_cases = [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)]
    rational_quad_cases = [
        ("cos(pi/4)=sqrt2/2", 2, 0, 1, 1),
        ("cos(pi/6)=sqrt3/2", 3, 0, 1, 1),
        ("cos(pi/5)=phi/2", 5, 1, 1, 2),
        ("cos(2pi/5)=(phi-1)/2", 5, -1, 1, 2),
    ]
    rational_zphi_cases = [
        ("zphi_cos(pi/5)=phi/2", 0, 1, 1),
        ("zphi_cos(2pi/5)=(phi-1)/2", -1, 1, 1),
    ]
    false_positives = 0
    for p, q in rational_rat_cases:
        if classify_cos_rat(p, q)["classification"] != "RATIONAL_OVER_PI":
            false_positives += 1
    for p, q in rational_sq_cases:
        if classify_cos_sq_rat(p, q)["classification"] != "RATIONAL_OVER_PI":
            false_positives += 1
    for _, d, a, b, q in rational_quad_cases:
        if classify_quad_cos(d, a, b, q)["classification"] != "RATIONAL_OVER_PI":
            false_positives += 1
    for _, a, b, q in rational_zphi_cases:
        if classify_zphi_cos(a, b, q)["classification"] != "RATIONAL_OVER_PI":
            false_positives += 1
    ctrl_b_ok = false_positives == 0

    # Control C: Tampered source anchor rejection via real verify_anchor_table
    tampered_entries = [dict(e) for e in anchor_entries]
    orig_sha = tampered_entries[0]["expected_sha256"]
    flipped = ("0" if orig_sha[0] != "0" else "1") + orig_sha[1:]
    tampered_entries[0]["expected_sha256"] = flipped
    tampered_anchor_res = verify_anchor_table(expedition_root, tampered_entries)
    ctrl_c_ok = (
        tampered_anchor_res["passed"] is False
        and len(tampered_anchor_res["mismatches"]) == 1
        and tampered_anchor_res["mismatches"][0]["reason"] == "sha256_mismatch"
    )

    # Control D: Tampered axiom audit rejection via real parse_axiom_audit_output
    expected_demo = ["TrigCReal.demoA", "TrigCReal.demoB"]
    tampered_axiom_cases = {
        "classical_choice_rejected": (
            "'TrigCReal.demoA' depends on axioms: [propext, Classical.choice]\n"
            "'TrigCReal.demoB' does not depend on any axioms\n"
        ),
        "sorry_ax_rejected": (
            "'TrigCReal.demoA' depends on axioms: [sorryAx]\n"
            "'TrigCReal.demoB' does not depend on any axioms\n"
        ),
        "of_reduce_bool_rejected": (
            "'TrigCReal.demoA' depends on axioms: [Lean.ofReduceBool]\n"
            "'TrigCReal.demoB' does not depend on any axioms\n"
        ),
        "missing_decl_rejected": "'TrigCReal.demoA' does not depend on any axioms\n",
    }
    tampered_axiom_results: dict[str, bool] = {}
    ctrl_d_ok = True
    for cname, sample_out in tampered_axiom_cases.items():
        parsed = parse_axiom_audit_output(sample_out, expected_demo)
        rejected = parsed["passed"] is False
        tampered_axiom_results[cname] = rejected
        if not rejected:
            ctrl_d_ok = False

    return {
        "passed": bool(ctrl_a_ok and ctrl_b_ok and ctrl_c_ok and ctrl_d_ok),
        "control_a_out_of_range_rejection": {
            "passed": ctrl_a_ok,
            "valid_probe_1_3_accepted": bool(valid_probe["ok"]),
            "cases": out_of_range_results,
        },
        "control_b_rational_zero_false_positives": {
            "passed": ctrl_b_ok,
            "rational_cases_tested": (
                len(rational_rat_cases)
                + len(rational_sq_cases)
                + len(rational_quad_cases)
                + len(rational_zphi_cases)
            ),
            "false_positive_irrational_count": false_positives,
        },
        "control_c_tampered_anchor_rejection": {
            "passed": ctrl_c_ok,
            "detected_mismatch_count": len(tampered_anchor_res["mismatches"]),
        },
        "control_d_tampered_axiom_rejection": {
            "passed": ctrl_d_ok,
            "cases": tampered_axiom_results,
        },
    }


def run_hygiene_check(arm1_root: Path, track_root: Path) -> dict[str, Any]:
    """Verify zero bloat, zero symlinks, zero CRLF, zero .lake, zero home-path literals."""
    weights_count = 0
    elf_count = 0
    pyc_count = 0
    crlf_count = 0
    symlink_count = 0
    home_leak_count = 0
    lake_dirs_count = 0

    for root_dir, dirnames, filenames in os.walk(arm1_root, followlinks=False):
        rpath = Path(root_dir)
        for dname in list(dirnames):
            dpath = rpath / dname
            if dpath.is_symlink():
                symlink_count += 1
            if dname == ".lake":
                lake_dirs_count += 1
            if dname == "__pycache__":
                pyc_count += 1
        for fname in filenames:
            fpath = rpath / fname
            if fpath.is_symlink():
                symlink_count += 1
                continue
            suffix = fpath.suffix.lower()
            if suffix in WEIGHT_EXTENSIONS:
                weights_count += 1
            if suffix in (".pyc", ".pyo"):
                pyc_count += 1
            raw = _read_bytes_safe(fpath)
            if raw.startswith(b"\x7fELF"):
                elf_count += 1
            if b"\r\n" in raw:
                crlf_count += 1
            if suffix in (".py", ".lean", ".toml", ".json", ".md") or fname == "lean-toolchain":
                text = raw.decode("utf-8")
                if NEEDLE_HOME_PREFIX in text:
                    home_leak_count += 1

    for p in track_root.rglob(".lake"):
        if p.is_dir():
            lake_dirs_count += 1

    # Confirm zero bare assert statements in arm1_verify.py itself
    verify_script_text = _read_text_safe(arm1_root / "arm1_verify.py")
    bare_assert_count = len(re.findall(r"^\s*assert\b", verify_script_text, re.M))

    passed = (
        weights_count == 0
        and elf_count == 0
        and pyc_count == 0
        and crlf_count == 0
        and symlink_count == 0
        and home_leak_count == 0
        and lake_dirs_count == 0
        and bare_assert_count == 0
    )
    return {
        "passed": passed,
        "weights_count": weights_count,
        "elf_count": elf_count,
        "pyc_count": pyc_count,
        "crlf_count": crlf_count,
        "symlink_count": symlink_count,
        "home_path_leak_count": home_leak_count,
        "lake_dirs_count": lake_dirs_count,
        "bare_assert_count": bare_assert_count,
    }


def build_verdict(arm1_root: Path) -> dict[str, Any]:
    """Run all Arm 1 verification checks live and assemble canonical STAGE1_VERDICT."""
    track_root = arm1_root.parent
    expedition_root = track_root.parent

    # 1. Verify locked read-only anchors (PREREG, manifest, 6 S259 + 6 S250 Lean files)
    prereg_rel = f"{track_root.name}/PREREG_Q128.md"
    manifest_rel = f"{track_root.name}/SOURCE_ANCHOR_MANIFEST.json"
    manifest_obj = _load_json_strict(track_root / "SOURCE_ANCHOR_MANIFEST.json")
    if (
        not isinstance(manifest_obj, dict)
        or manifest_obj.get("schema") != EXPECTED_MANIFEST_SCHEMA
    ):
        raise VerificationError("Unexpected SOURCE_ANCHOR_MANIFEST.json schema")

    tracks_map = manifest_obj.get("tracks")
    if not isinstance(tracks_map, dict):
        raise VerificationError("Missing tracks table in SOURCE_ANCHOR_MANIFEST.json")

    anchor_entries: list[dict[str, Any]] = [
        {"rel_path": prereg_rel, "expected_sha256": EXPECTED_PREREG_SHA256},
        {"rel_path": manifest_rel, "expected_sha256": EXPECTED_MANIFEST_SHA256},
    ]
    for track_key in ("S259_ArmC", "S250"):
        t_info = tracks_map.get(track_key)
        if not isinstance(t_info, dict) or not isinstance(t_info.get("files"), list):
            raise VerificationError(f"Missing {track_key} files in manifest")
        for fobj in t_info["files"]:
            anchor_entries.append(
                {
                    "rel_path": fobj["rel_path"],
                    "expected_sha256": fobj["sha256"],
                    "expected_bytes": fobj["bytes"],
                }
            )

    anchor_check = verify_anchor_table(expedition_root, anchor_entries)
    lean_check = verify_lean_engine(arm1_root, track_root)
    oracle_check = run_exact_oracle_checks()
    r5_check = run_r5_controls(expedition_root, anchor_entries)
    hygiene_check = run_hygiene_check(arm1_root, track_root)

    kg_1_1 = bool(lean_check["passed_kg_1_1"])
    kg_1_2 = bool(
        kg_1_1
        and len(lean_check["missing_required_decls"]["KG_1_2"]) == 0
        and all(s["passed"] for s in oracle_check["rational_cosine_samples"])
        and all(s["passed"] for s in oracle_check["squared_rational_cosine_samples"])
    )
    kg_1_3 = bool(
        kg_1_1
        and len(lean_check["missing_required_decls"]["KG_1_3"]) == 0
        and oracle_check["archimedes_pi_bracket"]["passed"]
        and all(s["passed"] for s in oracle_check["quadratic_cosine_samples"])
    )
    kg_1_4 = bool(
        kg_1_1
        and len(lean_check["missing_required_decls"]["KG_1_4"]) == 0
        and all(
            c["residual_lt_1e_65"]
            for c in oracle_check["eleven_rational_angle_decimal_checks"]
        )
        and r5_check["passed"]
    )
    kg_1_5 = bool(anchor_check["passed"] and kg_1_1 and oracle_check["passed"])
    kg_1_6 = bool(hygiene_check["passed"] and kg_1_1)

    all_passed = all((kg_1_1, kg_1_2, kg_1_3, kg_1_4, kg_1_5, kg_1_6))

    return {
        "schema": "aletheia_s260_arm1_stage1_verdict_v1",
        "track": TRACK_ID,
        "experiment_id": EXPERIMENT_ID,
        "arm_id": ARM_ID,
        "verdict": "PASS" if all_passed else "FAIL",
        "gate_verification_scope": "full_live_lean_and_oracle",
        "axiom_verification_mode": "live_lean",
        "kill_gates": {
            "KG_1_1_pure_init_build_and_live_axioms": "PASS" if kg_1_1 else "FAIL",
            "KG_1_2_universal_arccos_and_niven": "PASS" if kg_1_2 else "FAIL",
            "KG_1_3_sqrt_ring_embeddings_quad_criterion_archimedes": (
                "PASS" if kg_1_3 else "FAIL"
            ),
            "KG_1_4_r5_eleven_rational_controls_and_negative_controls": (
                "PASS" if kg_1_4 else "FAIL"
            ),
            "KG_1_5_anchor_integrity_and_exact_oracle_rederivation": (
                "PASS" if kg_1_5 else "FAIL"
            ),
            "KG_1_6_hygiene_zero_bloat_and_api_handoff": "PASS" if kg_1_6 else "FAIL",
        },
        "read_only_anchors": {
            "passed": anchor_check["passed"],
            "prereg_sha256": EXPECTED_PREREG_SHA256,
            "source_anchor_manifest_sha256": EXPECTED_MANIFEST_SHA256,
            "total_anchors_verified": anchor_check["verified_entries"],
            "s259_armc_lean_files": len(tracks_map["S259_ArmC"]["files"]),
            "s250_core_lean_files": len(tracks_map["S250"]["files"]),
            "mismatches": anchor_check["mismatches"],
        },
        "lean_engine": lean_check,
        "exact_oracle": oracle_check,
        "r5_controls": r5_check,
        "hygiene": hygiene_check,
        "api_handoff_board_seq": 5613,
    }


def render_stage1_report(verdict: dict[str, Any]) -> str:
    """Programmatically render STAGE1_REPORT.md deterministically from STAGE1_VERDICT."""
    lean = verdict["lean_engine"]
    ax = lean["axiom_audit"]
    anc = verdict["read_only_anchors"]
    ora = verdict["exact_oracle"]
    r5 = verdict["r5_controls"]
    hyg = verdict["hygiene"]
    kgs = verdict["kill_gates"]

    lines: list[str] = [
        f"# {verdict['track']} / {verdict['experiment_id']} — Arm 1 Stage 1 Report (`{verdict['arm_id']}`)",
        "",
        f"- **Overall Verdict:** `{verdict['verdict']}`",
        f"- **Verification Scope:** `{verdict['gate_verification_scope']}` (`axiom_verification_mode={verdict['axiom_verification_mode']}`)",
        f"- **Lean Toolchain:** `{lean['toolchain']}` (pure `Init`, `0` Mathlib, `packages: []`, `0` `[[require]]`)",
        f"- **Live Audited Public Declarations:** `{ax['audited_decl_count']}` / `{lean['public_decl_count']}` (`100%` coverage across `8` modules)",
        f"- **Unique Axioms Observed:** `{', '.join(ax['unique_axioms'])}` (`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`; `{ax['zero_axiom_decl_count']}` zero-axiom decls)",
        f"- **Peer API Handoff:** Board `#{verdict['api_handoff_board_seq']}` (frozen `arm1_niven_engine/Lean/` published to peer arms)",
        "",
        "## 1. Kill-Gate Verdicts (`KG_1_1 .. KG_1_6`)",
        "",
        "| Kill Gate | Status |",
        "| --- | --- |",
    ]
    for kname, status in kgs.items():
        lines.append(f"| `{kname}` | `{status}` |")

    lines.extend(
        [
            "",
            "## 2. Locked Read-Only Anchor Integrity",
            "",
            f"- `PREREG_Q128.md`: `sha256:{anc['prereg_sha256']}`",
            f"- `SOURCE_ANCHOR_MANIFEST.json`: `sha256:{anc['source_anchor_manifest_sha256']}`",
            f"- Read-only Lean anchors verified on disk: `{anc['s259_armc_lean_files']}` (`S259_ArmC`) + `{anc['s250_core_lean_files']}` (`S250`) + `2` manifests = `{anc['total_anchors_verified']}` total (`mismatches={len(anc['mismatches'])}`).",
            "",
            "## 3. Pure-`Init` `TrigCReal` Library Manifest (`arm1_niven_engine/Lean/`)",
            "",
            "| File | Lines | Bytes | Public Decls | SHA-256 |",
            "| --- | ---: | ---: | ---: | --- |",
        ]
    )
    for rel in LEAN_PACKAGE_FILES:
        meta = lean["file_hashes"][rel]
        dcount = lean["module_decl_counts"].get(rel, 0)
        dcell = str(dcount) if rel in LEAN_MODULES else "-"
        lines.append(
            f"| `{rel}` | {meta['lines']} | {meta['bytes']} | {dcell} | `{meta['sha256']}` |"
        )

    arch = ora["archimedes_pi_bracket"]
    lines.extend(
        [
            "",
            "## 4. Independent Exact `Fraction` & 80-Digit `Decimal` Cross-Checks",
            "",
            f"- **Archimedes Bracket (`223/71 < pi < 22/7`):** `passed={arch['passed']}` (`pi ≈ {arch['pi_30d']}`, `cosPartialQ(223/142, 12) > 0`: `{arch['cosPartialQ_223_142_12_positive']}`, `cosPartialQ(11/7, 10) < 0`: `{arch['cosPartialQ_11_7_10_negative']}`).",
            f"- **Universal Rational Cosine Samples (`{len(ora['rational_cosine_samples'])}` tested):**",
            "",
            "| `p/q` | Classification | `arccos(p/q)/pi` (20d) | `|cos(theta) - p/q| < 1e-65` |",
            "| --- | --- | --- | --- |",
        ]
    )
    for row in ora["rational_cosine_samples"]:
        lines.append(
            f"| `{row['p']}/{row['q']}` | `{row['classification']}` | `{row['theta_over_pi_20d']}` | `{row['cos_residual_lt_1e_65']}` |"
        )

    lines.extend(
        [
            "",
            f"- **Squared Rational Cosine Samples (`{len(ora['squared_rational_cosine_samples'])}` tested):**",
            "",
            "| `4 cos^2(theta)` | Classification | `theta/pi` (20d) | Residual `< 1e-65` |",
            "| --- | --- | --- | --- |",
        ]
    )
    for row in ora["squared_rational_cosine_samples"]:
        lines.append(
            f"| `{row['four_cos_sq']}` | `{row['classification']}` | `{row['theta_over_pi_20d']}` | `{row['four_cos_sq_residual_lt_1e_65']}` |"
        )

    lines.extend(
        [
            "",
            f"- **Quadratic-Algebraic Cosine Samples (`{len(ora['quadratic_cosine_samples'])}` tested):**",
            "",
            "| Target | Ring | `(d, a, b, q)` | Mode | Norm | Galois Conj (12d) | `psi/pi` (20d) | Residual `< 1e-65` |",
            "| --- | --- | --- | --- | ---: | --- | --- | --- |",
        ]
    )
    for row in ora["quadratic_cosine_samples"]:
        lines.append(
            f"| `{row['label']}` | `{row['ring']}` | `({row['d']}, {row['a']}, {row['b']}, {row['q']})` | `{row['expected_mode']}` | `{row['norm']}` | `{row['galois_conjugate_12d']}` | `{row['psi_over_pi_20d']}` | `{row['residual_lt_1e_65']}` |"
        )

    lines.extend(
        [
            "",
            "## 5. Domain-Valid R5 Controls & Hygiene",
            "",
            f"- **11 Constructive `CReal` Exact Rational Controls (`all_eleven_rational_controls`):** all `11/11` machine-proved on `CReal` with explicit `IsRealPiRational` witnesses and verified to `< 1e-65` in 80-digit `Decimal`.",
            f"- **Control A (Out-of-Range `p/q` Rejection):** `passed={r5['control_a_out_of_range_rejection']['passed']}` (`5/5` invalid inputs `(1,1), (-1,1), (3,2), (-5,3), (1,0)` rejected; `(1,3)` accepted).",
            f"- **Control B (Rational-Angle Zero False Positives):** `passed={r5['control_b_rational_zero_false_positives']['passed']}` (`{r5['control_b_rational_zero_false_positives']['rational_cases_tested']}` rational cases tested, `false_positives={r5['control_b_rational_zero_false_positives']['false_positive_irrational_count']}`).",
            f"- **Control C (Tampered Source Anchor Rejection):** `passed={r5['control_c_tampered_anchor_rejection']['passed']}` (`detected_mismatches={r5['control_c_tampered_anchor_rejection']['detected_mismatch_count']}`).",
            f"- **Control D (Tampered Axiom Audit Rejection):** `passed={r5['control_d_tampered_axiom_rejection']['passed']}` (`4/4` synthetic injections rejected by live parser).",
            f"- **Hygiene Counters:** `weights={hyg['weights_count']}`, `elf={hyg['elf_count']}`, `pyc={hyg['pyc_count']}`, `crlf={hyg['crlf_count']}`, `symlinks={hyg['symlink_count']}`, `lake_dirs={hyg['lake_dirs_count']}`, `home_leaks={hyg['home_path_leak_count']}`, `bare_asserts={hyg['bare_assert_count']}`.",
            "",
            "## 6. Key Architecture Note (`CReal.le` Kernel Normalization)",
            "",
            "- `TrigCReal/ConstructiveReal.lean` wraps `CReal.le` in a 1-field `structure le (x y : CReal) : Prop where raw : leRaw x y` (preserving `x ≤ y` syntax and `{propext, Quot.sound}` axioms) so Lean kernel `whnf` never unfolds `CReal.le` into deep `RegReal` approximation towers on inequalities involving `piCReal`, `sqrtCReal`, or `phiCReal`.",
            "",
        ]
    )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Track S260 Arm 1 pure-Init TrigCReal verifier and Stage 1 emitter."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Re-run full live verification and assert exact match with on-disk STAGE1_VERDICT.json and STAGE1_REPORT.md.",
    )
    args = parser.parse_args(argv)

    arm1_root = Path(__file__).resolve().parent
    verdict_path = arm1_root / "STAGE1_VERDICT.json"
    report_path = arm1_root / "STAGE1_REPORT.md"

    verdict = build_verdict(arm1_root)
    verdict_bytes = _canonical_json_bytes(verdict)
    report_text = render_stage1_report(verdict)
    report_bytes = report_text.encode("utf-8")

    if verdict["verdict"] != "PASS":
        sys.stderr.write(
            f"[arm1_verify] FAIL: kill_gates={json.dumps(verdict['kill_gates'], sort_keys=True)}\n"
        )
        return 1

    if args.check:
        if not verdict_path.is_file() or not report_path.is_file():
            sys.stderr.write(
                "[arm1_verify] --check FAIL: STAGE1_VERDICT.json or STAGE1_REPORT.md missing\n"
            )
            return 1
        on_disk_verdict_raw = _read_bytes_safe(verdict_path)
        on_disk_verdict_obj = _load_json_strict(verdict_path)
        on_disk_report_raw = _read_bytes_safe(report_path)

        if not _strict_json_eq(verdict, on_disk_verdict_obj):
            sys.stderr.write(
                "[arm1_verify] --check FAIL: strict JSON mismatch against STAGE1_VERDICT.json\n"
            )
            return 1
        if on_disk_verdict_raw != verdict_bytes:
            sys.stderr.write(
                "[arm1_verify] --check FAIL: canonical byte mismatch against STAGE1_VERDICT.json\n"
            )
            return 1
        if on_disk_report_raw != report_bytes:
            sys.stderr.write(
                "[arm1_verify] --check FAIL: exact byte mismatch against STAGE1_REPORT.md\n"
            )
            return 1
        sys.stdout.write(
            f"[arm1_verify] --check PASS | decls={verdict['lean_engine']['axiom_audit']['audited_decl_count']} "
            f"| axioms={verdict['lean_engine']['axiom_audit']['unique_axioms']} "
            f"| verdict_sha256={_sha256_bytes(verdict_bytes)} "
            f"| report_sha256={_sha256_bytes(report_bytes)}\n"
        )
        return 0

    verdict_path.write_bytes(verdict_bytes)
    report_path.write_bytes(report_bytes)
    sys.stdout.write(
        f"[arm1_verify] EMIT PASS | decls={verdict['lean_engine']['axiom_audit']['audited_decl_count']} "
        f"| axioms={verdict['lean_engine']['axiom_audit']['unique_axioms']} "
        f"| verdict_sha256={_sha256_bytes(verdict_bytes)} "
        f"| report_sha256={_sha256_bytes(report_bytes)}\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
