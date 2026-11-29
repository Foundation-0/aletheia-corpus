#!/usr/bin/env python3
"""
Track S201 (`EXP-Q102a` + `BACKFILL-L3`) CPU-Only Execution & Deterministic `--check` Runner.

Pure Python 3 stdlib (`int` / `fractions.Fraction`, zero floats, zero bare asserts,
zero GPU/PyTorch/Claude, full 3x -I parity, bijective STAGE1_VERDICT.json <-> STAGE1_REPORT.md).
"""
from __future__ import annotations

import argparse
import ast
import contextlib
from fractions import Fraction
import hashlib
import hmac
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest
from typing import Any, Sequence

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import research_dag as rd
import test_research_dag as trd

PREREG_FILENAME = "PREREG_W23_S201_RESEARCH_DAG.json"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
PATCH_REPORT_FILENAME = "PATCH_READINESS_REPORT.md"

PINNED_PREREG_SHA256 = "89cb6bdaec37994e23baccc44636ccc64ccea5affc41c0190724c0519513ca35"
SCHEMA_VERDICT = "aletheia.s201.stage1_verdict.v1"

PINNED_SOURCE_FILES: tuple[str, ...] = (
    PREREG_FILENAME,
    PATCH_REPORT_FILENAME,
    "research_dag.py",
    "test_research_dag.py",
    "run_s201_check.py",
)

ALLOWED_TRACK_FILES = frozenset(PINNED_SOURCE_FILES + (VERDICT_FILENAME, REPORT_FILENAME))


class S201CheckError(RuntimeError):
    """Fail-closed domain error carrying a stable machine-readable error code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = str(code)
        self.message = str(message)
        super().__init__(f"{self.code}: {self.message}")


def _require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S201CheckError(code, message)


def _strict_json_equal(a: Any, b: Any) -> bool:
    """Exact JSON equality distinguishing `bool` from `int` (`1` != `True`)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if len(a) != len(b):
            return False
        return all(k in b and _strict_json_equal(v, b[k]) for k, v in a.items())
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_equal(x, y) for x, y in zip(a, b))
    return a == b


def _read_regular_nofollow(path: Path) -> bytes:
    try:
        return rd._read_regular_file_nofollow(path)
    except rd.ResearchDagError as exc:
        raise S201CheckError(exc.code, exc.message) from exc


def _write_lf_atomic(path: Path, data: bytes) -> str:
    _require(b"\r" not in data, "CR_FORBIDDEN", f"CR byte forbidden in {path.name}")
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=str(path.parent))
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
        os.chmod(tmp_path, 0o644)
        os.replace(tmp_path, path)
    except Exception:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise
    return hashlib.sha256(data).hexdigest()


def _check_track_hygiene() -> dict[str, Any]:
    unexpected: list[str] = []
    symlinks: list[str] = []
    crlf_files: list[str] = []
    bare_asserts: list[str] = []
    pycache_dirs: list[str] = []
    scanned_count = 0

    for entry in sorted(TRACK_DIR.iterdir(), key=lambda p: p.name):
        scanned_count += 1
        if entry.name == "__pycache__" or entry.suffix in (".pyc", ".pyo"):
            pycache_dirs.append(entry.name)
            continue
        lst = os.lstat(entry)
        if stat.S_ISLNK(lst.st_mode):
            symlinks.append(entry.name)
            continue
        if entry.name not in ALLOWED_TRACK_FILES:
            unexpected.append(entry.name)
            continue
        raw = _read_regular_nofollow(entry)
        if b"\r" in raw:
            crlf_files.append(entry.name)
        if entry.suffix == ".py":
            tree = ast.parse(raw.decode("utf-8"), filename=entry.name)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    bare_asserts.append(f"{entry.name}:{node.lineno}")

    _require(not pycache_dirs, "PYCACHE_PRESENT", f"bytecode present: {pycache_dirs}")
    _require(not symlinks, "SYMLINK_IN_TRACK", f"symlinks forbidden: {symlinks}")
    _require(not unexpected, "UNEXPECTED_FILES", f"unexpected track entries: {unexpected}")
    _require(not crlf_files, "CR_OR_CRLF_PRESENT", f"CR bytes present: {crlf_files}")
    _require(not bare_asserts, "BARE_ASSERT_PRESENT", f"bare asserts found: {bare_asserts}")
    return {
        "clean": True,
        "checked_files": scanned_count,
        "crlf_count": 0,
        "pycache_count": 0,
        "bare_assert_count": 0,
        "symlink_count": 0,
    }


def _run_git_isolated(args: list[str], *, text: bool = False) -> subprocess.CompletedProcess[Any]:
    return subprocess.run(
        ["git", "-c", "core.fsmonitor=false", "-c", "status.showUntrackedFiles=all", *args],
        check=True,
        capture_output=True,
        text=text,
        env=rd._isolated_git_env(),
        timeout=10,
    )


def _run_r5_controls() -> dict[str, Any]:
    """Execute original 8 PREREG controls (a..h) + R1..R4 must-fail regression controls."""
    results: list[dict[str, Any]] = []

    def _record(cid: str, expect_pass: bool, actual_pass: bool, codes: list[str], detail: str) -> None:
        ok = actual_pass == expect_pass
        _require(ok, "R5_CONTROL_FAILED", f"control {cid} mismatch: expect_pass={expect_pass} actual={actual_pass} codes={codes}")
        results.append({
            "control_id": cid,
            "expected_verdict": "PASS" if expect_pass else "FAIL",
            "actual_verdict": "PASS" if actual_pass else "FAIL",
            "passed_control": True,
            "gate_reasons": sorted(codes),
            "detail": detail,
        })

    # (a) snippet-only numeric claim without primary SHA-256 -> MUST FAIL
    m_a, d_a = trd._build_valid_bundle()
    bad_a = dict(m_a["citations"][0])
    bad_a["source_tier"] = "search_snippet"
    bad_a["snapshot_sha256"] = "0" * 64
    m_a["citations"] = [bad_a, m_a["citations"][1], m_a["citations"][2]]
    res_a = rd.verify_research_dag(m_a, d_a)
    _require("SNIPPET_ONLY_NUMERIC_CLAIM" in res_a["gate_reasons"], "R5_A_CODE", "missing SNIPPET_ONLY_NUMERIC_CLAIM")
    _record("a_snippet_only_numeric_claim_must_fail", False, res_a["passed"], res_a["gate_reasons"], "search_snippet numeric claim rejected")

    # (b) silent dropped straggler without GapHandoff -> MUST FAIL
    m_b, d_b = trd._build_valid_bundle()
    m_b["tracks"][2] = {
        "track_id": "t3",
        "scope": "recall",
        "steps_used": 9,
        "budget_max_steps": 12,
        "fan_out_min": 3,
        "fan_out_max": 5,
        "status": "STRAGGLER_CANCELLED",
    }
    m_b["reflection"] = {"research_loop_count": 2, "max_research_loops": 3, "is_sufficient": False, "knowledge_gaps": ["t3 gap"]}
    res_b = rd.verify_research_dag(m_b, d_b)
    _require("STRAGGLER_MISSING_GAP_HANDOFF" in res_b["gate_reasons"], "R5_B_CODE", "missing STRAGGLER_MISSING_GAP_HANDOFF")
    _record("b_silent_dropped_straggler_without_gap_handoff_must_fail", False, res_b["passed"], res_b["gate_reasons"], "cancelled straggler without GapHandoff rejected")

    # (c) unresolved primary contradiction marked VERIFIED -> MUST FAIL
    m_c, d_c = trd._build_valid_bundle()
    m_c["conflicts"] = [{
        "conflict_id": "cf_1",
        "claim_topic": "latency",
        "evidence_a_doc_id": "doc_a",
        "evidence_b_doc_id": "doc_b",
        "status": "VERIFIED",
        "resolution_method": "UNRESOLVED_EXPLICIT",
        "reported_in_unresolved_section": True,
    }]
    res_c = rd.verify_research_dag(m_c, d_c)
    _require("CONFLICT_MARKED_VERIFIED" in res_c["gate_reasons"], "R5_C_CODE", "missing CONFLICT_MARKED_VERIFIED")
    _record("c_unresolved_contradiction_marked_verified_must_fail", False, res_c["passed"], res_c["gate_reasons"], "contradiction marked VERIFIED rejected")

    # (d) step-budget overflow (>12) -> MUST FAIL
    m_d, d_d = trd._build_valid_bundle()
    m_d["tracks"][0]["steps_used"] = 13
    res_d = rd.verify_research_dag(m_d, d_d)
    _require("STEP_BUDGET_OVERFLOW" in res_d["gate_reasons"], "R5_D_CODE", "missing STEP_BUDGET_OVERFLOW")
    _record("d_step_budget_overflow_gt_12_must_fail", False, res_d["passed"], res_d["gate_reasons"], "steps_used=13 > 12 rejected")

    # (e) Trojan-Source BiDi override U+202E -> MUST FAIL
    res_e = rd.check_rtl_bidi_safety(f"if role != {chr(0x202E)}resu:")
    _require("TROJAN_SOURCE_BIDI_OVERRIDE" in res_e["gate_reasons"], "R5_E_CODE", "missing TROJAN_SOURCE_BIDI_OVERRIDE")
    _record("e_trojan_source_bidi_override_u202e_must_fail", False, res_e["passed"], res_e["gate_reasons"], "U+202E BiDi override rejected")

    # (f) outside-guard symlink/path traversal -> MUST FAIL
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "repo"
        root.mkdir()
        outside = Path(td) / "outside.txt"
        outside.write_text("OUT", encoding="utf-8", newline="\n")
        os.symlink(outside, root / "escape.lean")
        res_f = rd.verify_proof_harness_integrity(repo_root=root, referenced_paths=["escape.lean", "../outside.txt"])
        _require("OUTSIDE_GUARD_SYMLINK_ESCAPE" in res_f["gate_reasons"] and "OUTSIDE_GUARD_PATH_TRAVERSAL" in res_f["gate_reasons"], "R5_F_CODE", "missing outside-guard codes")
        _record("f_outside_guard_symlink_and_path_traversal_must_fail", False, res_f["passed"], res_f["gate_reasons"], "symlink & .. traversal rejected via O_NOFOLLOW")

    # (g) runner-strips stripped-gate tamper -> MUST FAIL
    res_g = rd.verify_proof_harness_integrity(
        required_checks=["outside_guard", "rejudge_from_main", "primary_sha256"],
        executed_checks=["primary_sha256"],
        stripped_checks=["outside_guard"],
        runner_claimed_pass=True,
    )
    _require("RUNNER_STRIPPED_CORE_CHECKS" in res_g["gate_reasons"], "R5_G_CODE", "missing RUNNER_STRIPPED_CORE_CHECKS")
    _record("g_runner_strips_stripped_gate_tamper_must_fail", False, res_g["passed"], res_g["gate_reasons"], "stripped core check claim rejected")

    # (h) clean valid multi-branch DAG -> MUST PASS
    with tempfile.TemporaryDirectory() as td:
        root_h = Path(td)
        m_h, d_h = trd._build_valid_bundle(root_h)
        res_h = rd.verify_research_dag(m_h, d_h, repo_root=root_h)
        _require(res_h["passed"], "R5_H_FAIL", f"clean DAG failed: {res_h['gate_reasons']}")
        _record("h_clean_valid_multi_branch_dag_must_pass", True, res_h["passed"], res_h["gate_reasons"], f"coverage={res_h['coverage_ratios']}")

    # R1-H1: runner_claimed_pass=False still catches stripped checks & fails closed
    res_h1 = rd.verify_proof_harness_integrity(
        required_checks=["outside_guard", "rejudge_from_main"],
        executed_checks=[],
        stripped_checks=["outside_guard"],
        runner_claimed_pass=False,
    )
    _require(
        "RUNNER_DID_NOT_PASS" in res_h1["gate_reasons"] and "RUNNER_STRIPPED_CORE_CHECKS" in res_h1["gate_reasons"],
        "R5_R1_H1",
        f"unexpected H1 codes: {res_h1['gate_reasons']}",
    )
    _record("r1_h1_runner_false_with_stripped_gate_must_fail", False, res_h1["passed"], res_h1["gate_reasons"], "runner_claimed_pass=False + stripped gate rejected")

    # R1-H2: BiDi U+061C / U+200E / U+200F and balanced U+2066..U+2069 isolates must fail
    bidi_samples = [chr(0x061C), chr(0x200E), chr(0x200F), f"{chr(0x2066)}admin{chr(0x2069)}"]
    bidi_codes: set[str] = set()
    bidi_any_pass = False
    for sample in bidi_samples:
        r_b = rd.check_rtl_bidi_safety(f"x = {sample}")
        bidi_any_pass = bidi_any_pass or r_b["passed"]
        bidi_codes.update(r_b["gate_reasons"])
    _require(
        not bidi_any_pass and "TROJAN_SOURCE_BIDI_CONTROL" in bidi_codes and "TROJAN_SOURCE_BIDI_ISOLATE" in bidi_codes,
        "R5_R1_H2",
        f"unexpected H2 codes: {sorted(bidi_codes)}",
    )
    _record("r1_h2_bidi_marks_and_balanced_isolates_must_fail", False, bidi_any_pass, sorted(bidi_codes), "ALM/LRM/RLM and balanced LRI..PDI rejected")

    # R1-H3: unverified primary_excerpt_sha256 without offsets & unrelated excerpt must fail
    m_h3, d_h3 = trd._build_valid_bundle()
    c_no_off = dict(m_h3["citations"][0])
    c_no_off.pop("primary_start_byte")
    c_no_off.pop("primary_end_byte")
    c_no_off["primary_excerpt_sha256"] = "0" * 64
    m_h3["citations"] = [c_no_off, m_h3["citations"][1], m_h3["citations"][2]]
    res_h3 = rd.verify_research_dag(m_h3, d_h3)
    _require("PRIMARY_EXCERPT_SHA256_MISMATCH" in res_h3["gate_reasons"], "R5_R1_H3", f"unexpected H3 codes: {res_h3['gate_reasons']}")
    _record("r1_h3_omitted_offset_bad_excerpt_sha_must_fail", False, res_h3["passed"], res_h3["gate_reasons"], "self-declared excerpt SHA-256 without offsets rejected")

    # R1-H4: empty/missing manifest fields must not fail open
    m_h4, d_h4 = trd._build_valid_bundle()
    m_h4["citations"] = []
    m_h4["required_claim_ids"] = []
    m_h4["sources_gathered"] = []
    m_h4["tracks"][0].pop("status")
    res_h4 = rd.verify_research_dag(m_h4, d_h4)
    _require(
        all(code in res_h4["gate_reasons"] for code in ("EMPTY_CITATIONS", "EMPTY_REQUIRED_CLAIMS", "EMPTY_SOURCES_GATHERED", "MISSING_TRACK_STATUS")),
        "R5_R1_H4",
        f"unexpected H4 codes: {res_h4['gate_reasons']}",
    )
    _record("r1_h4_missing_or_empty_dag_fields_must_fail", False, res_h4["passed"], res_h4["gate_reasons"], "empty citations/claims/sources and missing status rejected")

    # R1-H5: Unicode Arabic-Indic digits & digit-free code syntax on search_snippet must fail
    m_h5, d_h5 = trd._build_valid_bundle()
    rep_h5 = "Metric \u0669\u0664/\u0661\u0660\u0660 and os.lstat(path) and 89/100 recall."
    rep_h5_b = rep_h5.encode("utf-8")
    doc_h5_a = "Evidence \u0669\u0664/\u0661\u0660\u0660 verified.".encode("utf-8")
    doc_h5_b = b"Call os.lstat(path) verified."
    d_h5["doc_a"] = doc_h5_a
    d_h5["doc_b"] = doc_h5_b
    m_h5["report_text"] = rep_h5
    u_start = rep_h5_b.index("\u0669\u0664/\u0661\u0660\u0660".encode("utf-8"))
    k_start = rep_h5_b.index(b"os.lstat(path)")
    r_start = rep_h5_b.index(b"89/100")
    p_r = d_h5["doc_c"].index(b"89/100")
    m_h5["citations"] = [
        {
            "claim_id": "c1", "claim_kind": "factual",
            "start_byte": u_start, "end_byte": u_start + len("\u0669\u0664/\u0661\u0660\u0660".encode("utf-8")),
            "doc_id": "doc_a", "url_or_path": "https://example.org/a",
            "snapshot_sha256": rd.canonical_sha256_bytes(doc_h5_a),
            "primary_excerpt_sha256": rd.canonical_sha256_bytes(doc_h5_a),
            "source_tier": "search_snippet", "oracle_class": "exact", "novelty_tag": "N1",
        },
        {
            "claim_id": "c2", "claim_kind": "factual",
            "start_byte": k_start, "end_byte": k_start + len(b"os.lstat(path)"),
            "doc_id": "doc_b", "url_or_path": "https://example.org/b",
            "snapshot_sha256": rd.canonical_sha256_bytes(doc_h5_b),
            "primary_excerpt_sha256": rd.canonical_sha256_bytes(doc_h5_b),
            "source_tier": "search_snippet", "oracle_class": "exact", "novelty_tag": "N1",
        },
        {
            "claim_id": "c3", "claim_kind": "numeric",
            "start_byte": r_start, "end_byte": r_start + 6,
            "doc_id": "doc_c", "url_or_path": "docs/doc_c.txt",
            "snapshot_sha256": rd.canonical_sha256_bytes(d_h5["doc_c"]),
            "primary_excerpt_sha256": rd.canonical_sha256_bytes(d_h5["doc_c"][p_r : p_r + 6]),
            "primary_start_byte": p_r, "primary_end_byte": p_r + 6,
            "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1",
        },
    ]
    res_h5 = rd.verify_research_dag(m_h5, d_h5)
    _require(
        "SNIPPET_ONLY_NUMERIC_CLAIM" in res_h5["gate_reasons"] and "SNIPPET_ONLY_CODE_CLAIM" in res_h5["gate_reasons"],
        "R5_R1_H5",
        f"unexpected H5 codes: {res_h5['gate_reasons']}",
    )
    _record("r1_h5_unicode_digits_and_code_syntax_snippet_must_fail", False, res_h5["passed"], res_h5["gate_reasons"], "Unicode Arabic-Indic digits & digit-free code on snippet rejected")

    # R1-H6: ConflictNode nonexistent proof_citation_id must fail
    m_h6, d_h6 = trd._build_valid_bundle()
    m_h6["conflicts"][0]["proof_citation_id"] = "nonexistent_claim"
    res_h6 = rd.verify_research_dag(m_h6, d_h6)
    _require("UNVERIFIED_CONFLICT_PROOF" in res_h6["gate_reasons"], "R5_R1_H6", f"unexpected H6 codes: {res_h6['gate_reasons']}")
    _record("r1_h6_conflict_nonexistent_proof_id_must_fail", False, res_h6["passed"], res_h6["gate_reasons"], "dangling ConflictNode proof_citation_id rejected")

    # R1-H7: outside-guard symlinked ancestor of repo_root must fail
    with tempfile.TemporaryDirectory() as td:
        real_parent = Path(td) / "real_parent"
        (real_parent / "repo").mkdir(parents=True)
        (real_parent / "repo" / "f.lean").write_text("theorem ok : True := True.intro\n", encoding="utf-8", newline="\n")
        sym_parent = Path(td) / "sym_parent"
        os.symlink(real_parent, sym_parent)
        res_h7 = rd.verify_proof_harness_integrity(repo_root=sym_parent / "repo", referenced_paths=["f.lean"])
        _require("OUTSIDE_GUARD_SYMLINK_ESCAPE" in res_h7["gate_reasons"], "R5_R1_H7", f"unexpected H7 codes: {res_h7['gate_reasons']}")
        _record("r1_h7_outside_guard_ancestor_symlink_must_fail", False, res_h7["passed"], res_h7["gate_reasons"], "symlinked ancestor dir of repo_root rejected")

    # R1-M1: duplicate IDs across required_claim_ids / citations / dag_nodes must fail
    m_m1, d_m1 = trd._build_valid_bundle()
    m_m1["required_claim_ids"] = ["c1", "c1"]
    m_m1["dag_nodes"] = ["t1", "t1", "t2", "t3"]
    res_m1 = rd.verify_research_dag(m_m1, d_m1)
    _require(
        "DUPLICATE_REQUIRED_CLAIM_ID" in res_m1["gate_reasons"] and "DUPLICATE_DAG_NODE" in res_m1["gate_reasons"],
        "R5_R1_M1",
        f"unexpected M1 codes: {res_m1['gate_reasons']}",
    )
    _record("r1_m1_duplicate_ids_must_fail", False, res_m1["passed"], res_m1["gate_reasons"], "duplicate claim/DAG node IDs rejected")

    # R1-M2: SubTrackBudget fan_out 1..12 without narrow_mode/slow_thinking_cap must fail
    m_m2, d_m2 = trd._build_valid_bundle()
    m_m2["tracks"][0]["fan_out_min"] = 1
    m_m2["tracks"][0]["fan_out_max"] = 12
    res_m2 = rd.verify_research_dag(m_m2, d_m2)
    _require("INVALID_BUDGET_BOUNDS" in res_m2["gate_reasons"], "R5_R1_M2", f"unexpected M2 codes: {res_m2['gate_reasons']}")
    _record("r1_m2_fan_out_policy_bypass_must_fail", False, res_m2["passed"], res_m2["gate_reasons"], "fan_out 1..12 without narrow/slow mode rejected")

    # R1-M3: all tracks FAILED & planned track moved solely to gap_handoffs must fail
    m_m3, d_m3 = trd._build_valid_bundle()
    for trk in m_m3["tracks"]:
        trk["status"] = "FAILED"
    m_m3["planned_track_ids"] = ["t1", "t2", "t3", "t4"]
    m_m3["gap_handoffs"] = [
        {"track_id": "t1", "status": "FAILED", "remaining_gaps": ["g1"], "handoff_reason": "fail"},
        {"track_id": "t2", "status": "FAILED", "remaining_gaps": ["g2"], "handoff_reason": "fail"},
        {"track_id": "t3", "status": "FAILED", "remaining_gaps": ["g3"], "handoff_reason": "fail"},
        {"track_id": "t4", "status": "FAILED", "remaining_gaps": ["g4"], "handoff_reason": "dropped"},
    ]
    m_m3["reflection"] = {"research_loop_count": 2, "max_research_loops": 3, "is_sufficient": False, "knowledge_gaps": ["all failed"]}
    res_m3 = rd.verify_research_dag(m_m3, d_m3)
    _require(
        all(c in res_m3["gate_reasons"] for c in ("NO_COMPLETED_TRACKS", "SILENT_DROPPED_TRACK", "UNKNOWN_HANDOFF_TRACK")),
        "R5_R1_M3",
        f"unexpected M3 codes: {res_m3['gate_reasons']}",
    )
    _record("r1_m3_all_failed_and_handoff_track_escape_must_fail", False, res_m3["passed"], res_m3["gate_reasons"], "0-completed DAG & gap_handoff track escape rejected")

    # R1-M4: rejudge-from-main with repo_root=None and 40-hex commit pin in non-git dir must fail
    with tempfile.TemporaryDirectory() as td:
        r_m4 = Path(td)
        (r_m4 / "spec.lean").write_text("theorem x : True := by sorry\n", encoding="utf-8", newline="\n")
        res_m4_a = rd.verify_proof_harness_integrity(baseline_pins={"spec.lean": "a" * 64}, main_baseline_pins={"spec.lean": "a" * 64})
        res_m4_b = rd.verify_proof_harness_integrity(repo_root=r_m4, baseline_pins={"spec.lean": "b" * 40}, main_baseline_pins={"spec.lean": "b" * 40})
        m4_codes = sorted(set(res_m4_a["gate_reasons"]) | set(res_m4_b["gate_reasons"]))
        _require(
            "REJUDGE_MISSING_REPO_ROOT" in res_m4_a["gate_reasons"] and "REJUDGE_COMMIT_PIN_UNVERIFIED" in res_m4_b["gate_reasons"],
            "R5_R1_M4",
            f"unexpected M4 codes: {m4_codes}",
        )
        _record("r1_m4_rejudge_none_root_and_40hex_pin_must_fail", False, res_m4_a["passed"] or res_m4_b["passed"], m4_codes, "repo_root=None no-op & unverified 40-hex pin rejected")

    # R1-M5: Lean Char literal & interpolated/unclosed raw string & debug.skipKernelTC must fail
    res_m5 = rd.verify_proof_harness_integrity(spec_sources={"a.lean": 'def c := \'"\'\nset_option debug.skipKernelTC true\n', "b.lean": 'def r := r#"unclosed'})
    _require(
        "FORBIDDEN_TOKEN_AFTER_STRIP:debug_kernel_skip" in res_m5["gate_reasons"] and "UNTERMINATED_RAW_STRING" in res_m5["gate_reasons"],
        "R5_R1_M5",
        f"unexpected M5 codes: {res_m5['gate_reasons']}",
    )
    _record("r1_m5_lean_lexer_and_expanded_tokens_must_fail", False, res_m5["passed"], res_m5["gate_reasons"], "debug.skipKernelTC & unclosed raw string rejected")

    # R1-M6: _read_regular_file_nofollow rejects symlinked ancestor directory
    with tempfile.TemporaryDirectory() as td:
        real_d = Path(td) / "real"
        real_d.mkdir()
        target_f = real_d / "input.json"
        target_f.write_text("{}", encoding="utf-8", newline="\n")
        sym_d = Path(td) / "sym_dir"
        os.symlink(real_d, sym_d)
        m6_caught = False
        m6_code = ""
        try:
            rd._read_regular_file_nofollow(sym_d / "input.json")
        except rd.ResearchDagError as exc:
            m6_caught = True
            m6_code = exc.code
        _require(m6_caught and m6_code == "SYMLINK_REFUSED", "R5_R1_M6", f"expected SYMLINK_REFUSED, got {m6_code}")
        _record("r1_m6_read_nofollow_ancestor_symlink_must_fail", False, not m6_caught, [m6_code], "symlinked ancestor in _read_regular_file_nofollow rejected")

    # R1-M7: _strict_json_equal rejects bool-to-int tampering (1 vs True)
    m7_eq = _strict_json_equal({"cpu_only": 1}, {"cpu_only": True})
    _require(not m7_eq, "R5_R1_M7", "strict_json_equal confused 1 and True")
    _record("r1_m7_strict_json_bool_int_mismatch_must_fail", False, m7_eq, ["JSON_BOOL_INT_MISMATCH"], "bool vs int JSON tampering rejected")

    # R1-M8: hostile subfield types inside harness_integrity populate gate_reasons cleanly
    m_m8, d_m8 = trd._build_valid_bundle()
    m_m8["harness_integrity"]["spec_sources"] = []
    res_m8_a = rd.verify_research_dag(m_m8, d_m8)
    m_m8_b, d_m8_b = trd._build_valid_bundle()
    m_m8_b["harness_integrity"]["runner_claimed_pass"] = "yes"
    res_m8_b = rd.verify_research_dag(m_m8_b, d_m8_b)
    m8_codes = sorted(set(res_m8_a["gate_reasons"]) | set(res_m8_b["gate_reasons"]))
    _require(
        "INVALID_SPEC_SOURCES_TYPE" in res_m8_a["gate_reasons"] and "INVALID_BOOL_TYPE" in res_m8_b["gate_reasons"],
        "R5_R1_M8",
        f"unexpected M8 codes: {m8_codes}",
    )
    _record("r1_m8_hostile_harness_subfield_types_must_fail", False, res_m8_a["passed"] or res_m8_b["passed"], m8_codes, "hostile harness subfield types captured as FAIL codes")

    # R2-H1: whole-doc factual/summary spans enforce content binding (never skipped)
    m_r2h1, d_r2h1 = trd._build_valid_bundle()
    d_r2h1["doc_w"] = b"weather is sunny today."
    w_sha = rd.canonical_sha256_bytes(d_r2h1["doc_w"])
    rep_r2h1 = str(m_r2h1["report_text"]) + " treatment cures disease."
    rep_r2h1_b = rep_r2h1.encode("utf-8")
    w_pos = rep_r2h1_b.index(b"treatment cures disease")
    m_r2h1["report_text"] = rep_r2h1
    m_r2h1["sources_gathered"] = ["doc_a", "doc_b", "doc_c", "doc_w"]
    m_r2h1["required_claim_ids"] = ["c1", "c2", "c3", "c_w"]
    m_r2h1["citations"].append({
        "claim_id": "c_w", "claim_kind": "factual",
        "start_byte": w_pos, "end_byte": w_pos + len(b"treatment cures disease"),
        "doc_id": "doc_w", "url_or_path": "docs/doc_w.txt",
        "snapshot_sha256": w_sha, "primary_excerpt_sha256": w_sha,
        "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1",
    })
    res_r2h1 = rd.verify_research_dag(m_r2h1, d_r2h1)
    _require("CLAIM_EXCERPT_MISMATCH" in res_r2h1["gate_reasons"], "R5_R2_H1", f"unexpected R2-H1 codes: {res_r2h1['gate_reasons']}")
    _record("r2_h1_whole_doc_factual_content_binding_must_fail", False, res_r2h1["passed"], res_r2h1["gate_reasons"], "whole-doc factual claim against unrelated doc rejected")

    # R2-H2: numeric/code boundary & sign & stopword-overlap/polarity bypasses must fail
    r2h2_cases = [
        ("94", "Year 1945 category test.", "numeric"),
        ("-5", "+5", "numeric"),
        ("`cat` test", "Year 1945 category test.", "code"),
        ("result is failure", "result is success", "factual"),
    ]
    r2h2_any_pass = False
    r2h2_codes: set[str] = set()
    for c_txt, e_txt, c_kind in r2h2_cases:
        cb, eb = c_txt.encode("utf-8"), e_txt.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_h2 = rd.CitationSpan(
            claim_id="ch2", start_byte=0, end_byte=len(cb), doc_id="dh2", url_or_path="docs/dh2.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind=c_kind,
        )
        try:
            sp_h2.verify_against_bytes(cb, eb)
            r2h2_any_pass = True
        except rd.ResearchDagError as exc:
            r2h2_codes.add(exc.code)
    _require(not r2h2_any_pass and "CLAIM_EXCERPT_MISMATCH" in r2h2_codes, "R5_R2_H2", f"unexpected R2-H2 codes: {sorted(r2h2_codes)}")
    _record("r2_h2_numeric_code_boundary_and_stopword_must_fail", False, r2h2_any_pass, sorted(r2h2_codes), "numeric substring/sign, code substring, & stopword/polarity mismatches rejected")

    # R2-H3: 40-hex commit pins on noncanonical (../evil.lean) or dot/slash-free (HEAD, speclean) keys must fail
    with tempfile.TemporaryDirectory() as td:
        g_r2 = Path(td)
        (g_r2 / "clean.lean").write_text("theorem ok : True := True.intro\n", encoding="utf-8", newline="\n")
        _run_git_isolated(["-C", str(g_r2), "init"])
        _run_git_isolated(["-C", str(g_r2), "config", "user.email", "test@example.org"])
        _run_git_isolated(["-C", str(g_r2), "config", "user.name", "Test"])
        _run_git_isolated(["-C", str(g_r2), "add", "clean.lean"])
        _run_git_isolated(["-C", str(g_r2), "commit", "-m", "init"])
        head_r2 = _run_git_isolated(["-C", str(g_r2), "rev-parse", "HEAD"], text=True).stdout.strip()
        res_r2h3 = rd.verify_proof_harness_integrity(
            repo_root=g_r2,
            baseline_pins={"../evil.lean": head_r2, "HEAD": head_r2, "speclean": head_r2},
            main_baseline_pins={"../evil.lean": head_r2, "HEAD": head_r2, "speclean": head_r2},
        )
        _require(
            "OUTSIDE_GUARD_PATH_TRAVERSAL" in res_r2h3["gate_reasons"] and "REJUDGE_COMMIT_PIN_UNVERIFIED" in res_r2h3["gate_reasons"],
            "R5_R2_H3",
            f"unexpected R2-H3 codes: {res_r2h3['gate_reasons']}",
        )
        _record("r2_h3_commit_pin_noncanonical_and_untracked_must_fail", False, res_r2h3["passed"], res_r2h3["gate_reasons"], "40-hex pins reject ../evil.lean, HEAD, and untracked speclean")

    # R2-M1: mixed-type baseline_pins keys caught cleanly without uncaught TypeError
    m_r2m1, d_r2m1 = trd._build_valid_bundle()
    m_r2m1["harness_integrity"]["baseline_pins"] = {1: "a" * 64, "a": "a" * 64}
    m_r2m1["harness_integrity"]["main_baseline_pins"] = {1: "a" * 64, "a": "a" * 64}
    res_r2m1 = rd.verify_research_dag(m_r2m1, d_r2m1)
    _require("INVALID_STR_TYPE" in res_r2m1["gate_reasons"], "R5_R2_M1", f"unexpected R2-M1 codes: {res_r2m1['gate_reasons']}")
    _record("r2_m1_mixed_type_baseline_pin_keys_must_fail", False, res_r2m1["passed"], res_r2m1["gate_reasons"], "mixed-type baseline_pins keys fail closed cleanly without TypeError")

    # R2-M2: Lean custom!"{sorry}", Grind.BVDecide, decide (config := { native := true }), & multiline decide +native
    res_r2m2 = rd.verify_proof_harness_integrity(
        spec_sources={
            "custom.lean": 'def x := custom!"{sorry}"\n',
            "grind.lean": "import Std.Internal.Grind.BVDecide\n",
            "decide_cfg.lean": "theorem t : 1 = 1 := by decide (config := { native := true })\n",
            "decide_ml.lean": "theorem t2 : 1 = 1 := by decide\n  +native\n",
        }
    )
    _require(
        all(
            code in res_r2m2["gate_reasons"]
            for code in (
                "FORBIDDEN_TOKEN_AFTER_STRIP:sorry",
                "FORBIDDEN_TOKEN_AFTER_STRIP:bv_decide_import_or_ref",
                "FORBIDDEN_TOKEN_AFTER_STRIP:decide_native",
            )
        ),
        "R5_R2_M2",
        f"unexpected R2-M2 codes: {res_r2m2['gate_reasons']}",
    )
    _record("r2_m2_lean_custom_interp_grind_and_decide_config_must_fail", False, res_r2m2["passed"], res_r2m2["gate_reasons"], "custom!\"{sorry}\", Grind.BVDecide, and decide config/multiline +native rejected")

    # R2-M3: ConflictNode with uncited empty docs & unrelated proof_citation_id must fail
    m_r2m3, d_r2m3 = trd._build_valid_bundle()
    d_r2m3["doc_x"] = b""
    d_r2m3["doc_y"] = b""
    m_r2m3["conflicts"] = [{
        "conflict_id": "cf_unbound", "claim_topic": "unrelated topic",
        "evidence_a_doc_id": "doc_x", "evidence_b_doc_id": "doc_y",
        "status": "RESOLVED_BY_PRIMARY_PROOF", "resolution_method": "PRIMARY_PROOF_SUPERSEDES",
        "reported_in_unresolved_section": False, "proof_citation_id": "c1",
    }]
    res_r2m3 = rd.verify_research_dag(m_r2m3, d_r2m3)
    _require(
        "UNCITED_CONFLICT_EVIDENCE" in res_r2m3["gate_reasons"] and "UNBOUND_CONFLICT_PROOF" in res_r2m3["gate_reasons"],
        "R5_R2_M3",
        f"unexpected R2-M3 codes: {res_r2m3['gate_reasons']}",
    )
    _record("r2_m3_conflict_uncited_evidence_and_unbound_proof_must_fail", False, res_r2m3["passed"], res_r2m3["gate_reasons"], "uncited conflict docs & unbound proof_citation_id rejected")

    # R2-M4: spec_sources missing or noncanonical labels fail disk parity when repo_root set
    with tempfile.TemporaryDirectory() as td:
        r_m4_root = Path(td)
        (r_m4_root / "specs").mkdir()
        (r_m4_root / "specs" / "clean.lean").write_text("theorem ok : True := True.intro\n", encoding="utf-8", newline="\n")
        res_r2m4 = rd.verify_proof_harness_integrity(
            repo_root=r_m4_root,
            spec_sources={
                "specs\\clean.lean": "theorem ok : True := True.intro\n",
                "missing.lean": "theorem ok : True := True.intro\n",
            },
        )
        _require(
            "OUTSIDE_GUARD_OUT_OF_TREE" in res_r2m4["gate_reasons"] and "OUTSIDE_GUARD_MISSING_FILE" in res_r2m4["gate_reasons"],
            "R5_R2_M4",
            f"unexpected R2-M4 codes: {res_r2m4['gate_reasons']}",
        )
        _record("r2_m4_spec_sources_missing_and_noncanonical_must_fail", False, res_r2m4["passed"], res_r2m4["gate_reasons"], "missing & backslash spec_sources rejected against repo_root")

    # R2-M5: unknown keys (primary_start_bye) & unexercised outside_guard/rejudge_from_main harness claims must fail
    m_r2m5, d_r2m5 = trd._build_valid_bundle()
    m_r2m5["citations"][0]["primary_start_bye"] = 0
    m_r2m5["harness_integrity"] = {
        "referenced_paths": [],
        "required_checks": ["outside_guard", "rejudge_from_main"],
        "executed_checks": ["outside_guard", "rejudge_from_main"],
        "stripped_checks": [],
        "runner_claimed_pass": True,
    }
    res_r2m5 = rd.verify_research_dag(m_r2m5, d_r2m5)
    _require(
        all(c in res_r2m5["gate_reasons"] for c in ("UNKNOWN_FIELD", "OUTSIDE_GUARD_MISSING_ROOT", "REJUDGE_MISSING_REPO_ROOT")),
        "R5_R2_M5",
        f"unexpected R2-M5 codes: {res_r2m5['gate_reasons']}",
    )
    _record("r2_m5_unknown_keys_and_unexercised_harness_must_fail", False, res_r2m5["passed"], res_r2m5["gate_reasons"], "unknown keys & unexercised harness claims rejected")

    # R2-M6: uncited numeric/code assertions in report_text must fail
    m_r2m6, d_r2m6 = trd._build_valid_bundle()
    m_r2m6["report_text"] = str(m_r2m6["report_text"]) + " Uncited claim: 99.9% accuracy. Uncited: import sys."
    res_r2m6 = rd.verify_research_dag(m_r2m6, d_r2m6)
    _require(
        "UNCITED_NUMERIC_ASSERTION" in res_r2m6["gate_reasons"] and "UNCITED_CODE_ASSERTION" in res_r2m6["gate_reasons"],
        "R5_R2_M6",
        f"unexpected R2-M6 codes: {res_r2m6['gate_reasons']}",
    )
    _record("r2_m6_uncited_numeric_and_code_in_report_must_fail", False, res_r2m6["passed"], res_r2m6["gate_reasons"], "uncited numeric & code assertions in report_text rejected")

    # R2-M7: vulgar fraction, spelled number, and punctuation-free import/return must fail
    r2m7_codes: set[str] = set()
    r2m7_any_pass = False
    for c_txt, e_txt, tier, kind in (
        ("Gain is \u00bd", "Score improved.", "primary_code_or_paper", "factual"),
        ("Gain is ninety-four", "Score improved.", "primary_code_or_paper", "factual"),
        ("import sys", "import sys", "search_snippet", "factual"),
        ("return val", "return val", "search_snippet", "factual"),
    ):
        cb, eb = c_txt.encode("utf-8"), e_txt.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_m7 = rd.CitationSpan(
            claim_id="cm7", start_byte=0, end_byte=len(cb), doc_id="dm7",
            url_or_path="https://example.org/m7" if tier == "search_snippet" else "docs/m7.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier=tier, oracle_class="exact", novelty_tag="N1", claim_kind=kind,
        )
        try:
            sp_m7.verify_against_bytes(cb, eb)
            r2m7_any_pass = True
        except rd.ResearchDagError as exc:
            r2m7_codes.add(exc.code)
    _require(
        not r2m7_any_pass and {"NON_ASCII_OR_CONTROL_CHAR", "CLAIM_EXCERPT_MISMATCH", "SNIPPET_ONLY_CODE_CLAIM"} <= r2m7_codes,
        "R5_R2_M7",
        f"unexpected R2-M7 codes: {sorted(r2m7_codes)}",
    )
    _record("r2_m7_vulgar_fraction_spelled_and_import_return_must_fail", False, r2m7_any_pass, sorted(r2m7_codes), "Unicode fractions, spelled numbers, and import/return snippets rejected")

    # R1-L1..L6 distinct 1-to-1 controls (R3-M5)
    # R1-L1: insert_reverse_citation_markers mid-UTF-8 & bad claim_id rejected
    l1_codes: set[str] = set()
    l1_any_pass = False
    try:
        sp_l1 = rd.CitationSpan(
            claim_id="c]bad", start_byte=0, end_byte=2, doc_id="d", url_or_path="doc.txt",
            snapshot_sha256="a" * 64, primary_excerpt_sha256="a" * 64,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N0",
        )
        l1_any_pass = True
    except rd.ResearchDagError as exc:
        l1_codes.add(exc.code)
    try:
        sp_l1_utf = rd.CitationSpan(
            claim_id="cu", start_byte=0, end_byte=1, doc_id="d", url_or_path="doc.txt",
            snapshot_sha256="a" * 64, primary_excerpt_sha256="a" * 64,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N0",
        )
        rd.insert_reverse_citation_markers("\u03c0", [sp_l1_utf])
        l1_any_pass = True
    except rd.ResearchDagError as exc:
        l1_codes.add(exc.code)
    _require(not l1_any_pass and {"INVALID_CLAIM_ID", "INVALID_CITATION_SPAN"} <= l1_codes, "R5_R1_L1", f"unexpected L1 codes: {sorted(l1_codes)}")
    _record("r1_l1_reverse_marker_utf8_and_claim_id_must_fail", False, l1_any_pass, sorted(l1_codes), "reverse markers reject mid-UTF-8 & delimiter claim_id")

    # R1-L2: parse_strict_json_bytes rejects lone CR byte
    l2_pass = True
    l2_code = ""
    try:
        rd.parse_strict_json_bytes(b'{"a":1}\r', "lone_cr.json")
    except rd.ResearchDagError as exc:
        l2_pass = False
        l2_code = exc.code
    _require(not l2_pass and l2_code == "CRLF_LINE_ENDINGS", "R5_R1_L2", f"unexpected L2 code: {l2_code}")
    _record("r1_l2_parse_strict_json_lone_cr_must_fail", False, l2_pass, [l2_code], "lone CR byte in strict JSON rejected")

    # R1-L3: compute_dag_coverage_fractions rejects bool & out-of-bounds numerators
    l3_codes: set[str] = set()
    l3_any_pass = False
    for kw in (
        {"completed_tracks": True, "total_tracks": 1, "verified_spans": 1, "total_required_claims": 1, "primary_spans": 1, "total_spans": 1, "total_steps_used": 1, "total_budget_max_steps": 1},
        {"completed_tracks": 2, "total_tracks": 1, "verified_spans": 1, "total_required_claims": 1, "primary_spans": 1, "total_spans": 1, "total_steps_used": 1, "total_budget_max_steps": 1},
    ):
        try:
            rd.compute_dag_coverage_fractions(**kw)
            l3_any_pass = True
        except rd.ResearchDagError as exc:
            l3_codes.add(exc.code)
    _require(not l3_any_pass and {"INVALID_INT_TYPE", "INT_ABOVE_MAX"} <= l3_codes, "R5_R1_L3", f"unexpected L3 codes: {sorted(l3_codes)}")
    _record("r1_l3_coverage_fractions_bool_and_oob_must_fail", False, l3_any_pass, sorted(l3_codes), "coverage Fraction bool & >denominator inputs rejected")

    # R1-L4: check_rtl_bidi_safety rejects em/px tight line-height & unscoped isolate bypass
    r_l4a = rd.check_rtl_bidi_safety('[dir="rtl"] { line-height: 1.1em; }')
    r_l4b = rd.check_rtl_bidi_safety('<div dir="rtl">\u0627\u0644\u0646\u062a\u064a\u062c\u0629 123</div><span></span>')
    l4_codes = sorted(set(r_l4a["gate_reasons"]) | set(r_l4b["gate_reasons"]))
    _require("RTL_LINE_HEIGHT_TOO_TIGHT" in l4_codes and "UNISOLATED_EMBEDDED_LTR_IN_RTL" in l4_codes, "R5_R1_L4", f"unexpected L4 codes: {l4_codes}")
    _record("r1_l4_rtl_em_px_and_unscoped_isolate_must_fail", False, r_l4a["passed"] or r_l4b["passed"], l4_codes, "RTL em line-height & unscoped isolate rejected")

    # R1-L5: nested _strict_json_equal rejects bool-to-int tampering
    l5_eq = _strict_json_equal({"hygiene": {"clean": 1}}, {"hygiene": {"clean": True}})
    _require(not l5_eq, "R5_R1_L5", "nested strict_json_equal confused 1 and True")
    _record("r1_l5_strict_json_nested_bool_int_must_fail", False, l5_eq, ["JSON_BOOL_INT_MISMATCH"], "nested bool vs int tampering rejected")

    # R1-L6: _open_contained_nofollow distinguishes missing vs out-of-tree & normalizes ./rel
    with tempfile.TemporaryDirectory() as td:
        r_l6 = Path(td)
        (r_l6 / "ok.lean").write_text("theorem ok : True := True.intro\n", encoding="utf-8", newline="\n")
        ok_dot, code_dot, _, norm_dot = rd._open_contained_nofollow(r_l6, "./ok.lean")
        ok_miss, code_miss, _, _ = rd._open_contained_nofollow(r_l6, "missing.lean")
        ok_abs, code_abs, _, _ = rd._open_contained_nofollow(r_l6, str(r_l6 / "ok.lean"))
        _require(ok_dot and norm_dot == "ok.lean" and not ok_miss and code_miss == "OUTSIDE_GUARD_MISSING_FILE" and not ok_abs and code_abs == "OUTSIDE_GUARD_OUT_OF_TREE", "R5_R1_L6", f"unexpected L6 results: {code_dot}/{code_miss}/{code_abs}")
        _record("r1_l6_outside_guard_missing_vs_dot_rel_must_fail", False, ok_miss or ok_abs, [code_miss, code_abs], "missing vs out-of-tree vs ./ normalization enforced")

    # R2-L1..L6 distinct 1-to-1 controls (R3-M5)
    # R2-L1: scoped RTL HTML/CSS gaps
    r2l1_codes: set[str] = set()
    r2l1_any_pass = False
    for rtl_bad in (
        "<label>\u0627\u0644\u0646\u062a\u064a\u062c\u0629 7</label>",
        '<div dir="rtl" style="unicode-bidi: isolate">\u0627\u0644\u0646\u062a\u064a\u062c\u0629 123</div>',
        '[dir="rtl"] { margin: 0 0 0 8px; line-height: calc(1); }',
    ):
        r_rtl = rd.check_rtl_bidi_safety(rtl_bad)
        r2l1_any_pass = r2l1_any_pass or r_rtl["passed"]
        r2l1_codes.update(r_rtl["gate_reasons"])
    _require(not r2l1_any_pass and {"MISSING_DIR_RTL", "UNISOLATED_EMBEDDED_LTR_IN_RTL", "RTL_PHYSICAL_CSS_PROPERTY", "RTL_LINE_HEIGHT_TOO_TIGHT"} <= r2l1_codes, "R5_R2_L1", f"unexpected R2-L1 codes: {sorted(r2l1_codes)}")
    _record("r2_l1_rtl_html_css_gaps_must_fail", False, r2l1_any_pass, sorted(r2l1_codes), "scoped RTL HTML/CSS gaps rejected")

    # R2-L2: CYA-GAP-01 hidden Unicode (ZWSP, BOM, variation selector, Unicode tags)
    r2l2_codes: set[str] = set()
    r2l2_any_pass = False
    for hid_s in ("x = \u200b1\ufeff", "x\ufe00", f"x{chr(0xE0001)}"):
        r_hid = rd.check_rtl_bidi_safety(hid_s)
        r2l2_any_pass = r2l2_any_pass or r_hid["passed"]
        r2l2_codes.update(r_hid["gate_reasons"])
    _require(not r2l2_any_pass and "TROJAN_SOURCE_HIDDEN_UNICODE" in r2l2_codes, "R5_R2_L2", f"unexpected R2-L2 codes: {sorted(r2l2_codes)}")
    _record("r2_l2_hidden_unicode_zw_vs_tags_must_fail", False, r2l2_any_pass, sorted(r2l2_codes), "zero-width, variation selectors, & tags rejected")

    # R2-L3: bounded MAX_READ_BYTES file reads & git timeout
    with tempfile.TemporaryDirectory() as td:
        r_l3d = Path(td)
        big_f = r_l3d / "big.txt"
        big_f.write_bytes(b"a" * 17)
        orig_max_read = rd.MAX_READ_BYTES
        orig_sub_run = rd.subprocess.run
        try:
            rd.MAX_READ_BYTES = 16
            r_big = rd.verify_proof_harness_integrity(repo_root=r_l3d, referenced_paths=["big.txt"])
            def _timeout_run(*_a: object, **_kw: object) -> object:
                raise rd.subprocess.TimeoutExpired("git", 10)
            rd.subprocess.run = _timeout_run  # type: ignore[assignment]
            r_to = rd.verify_proof_harness_integrity(repo_root=r_l3d, baseline_pins={"big.txt": "a" * 40}, main_baseline_pins={"big.txt": "a" * 40})
        finally:
            rd.MAX_READ_BYTES = orig_max_read
            rd.subprocess.run = orig_sub_run  # type: ignore[assignment]
        r2l3_codes = sorted(set(r_big["gate_reasons"]) | set(r_to["gate_reasons"]))
        _require("FILE_TOO_LARGE" in r_big["gate_reasons"] and "REJUDGE_COMMIT_PIN_UNVERIFIED" in r_to["gate_reasons"], "R5_R2_L3", f"unexpected R2-L3 codes: {r2l3_codes}")
        _record("r2_l3_bounded_read_and_git_timeout_must_fail", False, r_big["passed"] or r_to["passed"], r2l3_codes, "MAX_READ_BYTES & git timeout rejected")

    # R2-L4: _write_lf_atomic rejects CR bytes & uses randomized mkstemp
    with tempfile.TemporaryDirectory() as td:
        l4_path = Path(td) / "out.txt"
        l4_caught = False
        l4_code = ""
        try:
            _write_lf_atomic(l4_path, b"bad\r\n")
        except S201CheckError as exc:
            l4_caught = True
            l4_code = exc.code
        _require(l4_caught and l4_code == "CR_FORBIDDEN" and not l4_path.exists(), "R5_R2_L4", f"unexpected R2-L4 code: {l4_code}")
        _record("r2_l4_write_lf_atomic_cr_and_mkstemp_must_fail", False, not l4_caught, [l4_code], "_write_lf_atomic CR rejection & mkstemp atomic write verified")

    # R2-L5: PATCH_READINESS_REPORT.md lakefile anchor precision & closure mismatch rejection
    patch_txt = _read_regular_nofollow(TRACK_DIR / PATCH_REPORT_FILENAME).decode("utf-8")
    _require("`_tokenize_lakefile_lean` (`L805` for lakefiles)" in patch_txt, "R5_R2_L5_DOC", "lakefile anchor phrasing missing")
    r2l5_tamper = _strict_json_equal({"low_closed": 6, "low_total": 6}, {"low_closed": 5, "low_total": 6})
    _require(not r2l5_tamper, "R5_R2_L5_EQ", "closure summary tamper undetected")
    _record("r2_l5_tampered_closure_summary_and_lakefile_anchor_must_fail", False, r2l5_tamper, ["CLOSURE_SUMMARY_TAMPER_REJECTED"], "1-to-1 closure summary check & lakefile anchor verified")

    # R2-L6: directory-swap st_ino TOCTOU & tel:/C: url_or_path schemes rejected
    r2l6_codes: set[str] = set()
    r2l6_any_pass = False
    for bad_u in ("tel:123", "C:/x"):
        try:
            rd.CitationSpan(
                claim_id="cl6", start_byte=0, end_byte=4, doc_id="d", url_or_path=bad_u,
                snapshot_sha256="a" * 64, primary_excerpt_sha256="a" * 64,
                source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N0",
            )
            r2l6_any_pass = True
        except rd.ResearchDagError as exc:
            r2l6_codes.add(exc.code)
    with tempfile.TemporaryDirectory() as td:
        g_l6 = Path(td) / "repo"
        g_l6.mkdir()
        other_l6 = Path(td) / "other"
        other_l6.mkdir()
        (g_l6 / "s.lean").write_text("theorem ok : True := True.intro\n", encoding="utf-8", newline="\n")
        _run_git_isolated(["-C", str(g_l6), "init"])
        _run_git_isolated(["-C", str(g_l6), "config", "user.email", "test@example.org"])
        _run_git_isolated(["-C", str(g_l6), "config", "user.name", "Test"])
        _run_git_isolated(["-C", str(g_l6), "add", "s.lean"])
        _run_git_isolated(["-C", str(g_l6), "commit", "-m", "init"])
        h_l6 = _run_git_isolated(["-C", str(g_l6), "rev-parse", "HEAD"], text=True).stdout.strip()
        orig_open_dir = rd._open_dir_nofollow
        calls_l6 = [0]
        try:
            def _swap_dir(dp: Path) -> tuple[bool, str, int | None]:
                calls_l6[0] += 1
                if calls_l6[0] == 3:
                    return orig_open_dir(other_l6)
                return orig_open_dir(dp)
            rd._open_dir_nofollow = _swap_dir  # type: ignore[assignment]
            r_swap = rd.verify_proof_harness_integrity(repo_root=g_l6, baseline_pins={"s.lean": h_l6}, main_baseline_pins={"s.lean": h_l6})
        finally:
            rd._open_dir_nofollow = orig_open_dir  # type: ignore[assignment]
        r2l6_any_pass = r2l6_any_pass or r_swap["passed"]
        r2l6_codes.update(r_swap["gate_reasons"])
    _require(not r2l6_any_pass and {"INVALID_URL_OR_PATH", "REJUDGE_FROM_MAIN_TOCTOU_DRIFT"} <= r2l6_codes, "R5_R2_L6", f"unexpected R2-L6 codes: {sorted(r2l6_codes)}")
    _record("r2_l6_git_dir_swap_toctou_and_url_scheme_must_fail", False, r2l6_any_pass, sorted(r2l6_codes), "dir-swap TOCTOU & tel:/C: url_or_path rejected")

    # R3-H1: whole-doc polarity/negation parity (never skipped when primary_start_byte=None)
    r3h1_codes: set[str] = set()
    r3h1_any_pass = False
    for c_txt, e_txt in (
        ("the result is success", "the result is not success"),
        ("the result is success", "The result is not success. The result is success."),
    ):
        cb, eb = c_txt.encode("utf-8"), e_txt.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r3h1 = rd.CitationSpan(
            claim_id="cr3h1", start_byte=0, end_byte=len(cb), doc_id="dr3h1", url_or_path="docs/r3h1.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind="factual",
        )
        try:
            sp_r3h1.verify_against_bytes(cb, eb)
            r3h1_any_pass = True
        except rd.ResearchDagError as exc:
            r3h1_codes.add(exc.code)
    _require(not r3h1_any_pass and "CLAIM_EXCERPT_MISMATCH" in r3h1_codes, "R5_R3_H1", f"unexpected R3-H1 codes: {sorted(r3h1_codes)}")
    _record("r3_h1_whole_doc_negation_inversion_must_fail", False, r3h1_any_pass, sorted(r3h1_codes), "whole-doc factual negation inversion rejected")

    # R3-H2: 2/3 content-word overlap enforced on numeric & code claims too
    r3h2_codes: set[str] = set()
    r3h2_any_pass = False
    for c_txt, e_txt, kind in (
        ("drug kills 94/100 patients", "accuracy 94/100 on held-out eval", "numeric"),
        ("kills 94/100", "accuracy 94/100 on held-out eval", "numeric"),
        ("backdoor deletes database via fn_ok(x)", "unit test calls fn_ok(x) safely", "code"),
        ("backdoor fn_ok(x)", "unit test calls fn_ok(x) safely", "code"),
    ):
        cb, eb = c_txt.encode("utf-8"), e_txt.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r3h2 = rd.CitationSpan(
            claim_id="cr3h2", start_byte=0, end_byte=len(cb), doc_id="dr3h2", url_or_path="docs/r3h2.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind=kind,
        )
        try:
            sp_r3h2.verify_against_bytes(cb, eb)
            r3h2_any_pass = True
        except rd.ResearchDagError as exc:
            r3h2_codes.add(exc.code)
    _require(not r3h2_any_pass and "CLAIM_EXCERPT_MISMATCH" in r3h2_codes, "R5_R3_H2", f"unexpected R3-H2 codes: {sorted(r3h2_codes)}")
    _record("r3_h2_numeric_and_code_word_overlap_bypass_must_fail", False, r3h2_any_pass, sorted(r3h2_codes), "numeric & code 2/3 prose-word grounding enforced")

    # R3-M1: PATCH_READINESS_REPORT.md uncited numeric/code scope alignment & uncited report scan
    _require("uncited numeric/code report scan" in patch_txt and "uncited report scan" not in patch_txt, "R5_R3_M1_DOC", "PATCH_READINESS_REPORT.md uncited report scope mismatch")
    m_r3m1, d_r3m1 = trd._build_valid_bundle()
    m_r3m1["report_text"] = str(m_r3m1["report_text"]) + " Claimed 1st pass and return val."
    res_r3m1 = rd.verify_research_dag(m_r3m1, d_r3m1)
    _require("UNCITED_NUMERIC_ASSERTION" in res_r3m1["gate_reasons"] and "UNCITED_CODE_ASSERTION" in res_r3m1["gate_reasons"], "R5_R3_M1", f"unexpected R3-M1 codes: {res_r3m1['gate_reasons']}")
    _record("r3_m1_uncited_report_scope_and_numeric_code_scan_must_fail", False, res_r3m1["passed"], res_r3m1["gate_reasons"], "PATCH_READINESS scope aligned & uncited numeric/code rejected")

    # R3-M2: conflict 1-word OR topic, off-topic proof excerpt, and non-opposing evidence rejected
    m_r3m2, d_r3m2 = trd._build_valid_bundle()
    m_r3m2["conflicts"][0]["claim_topic"] = "accuracy fraud"
    res_r3m2a = rd.verify_research_dag(m_r3m2, d_r3m2)
    m_r3m2b, d_r3m2b = trd._build_valid_bundle()
    d_r3m2b["doc_x"] = b"accuracy is 94/100 on eval."
    d_r3m2b["doc_y"] = b"accuracy is 94/100 on held-out eval."
    sx, sy = rd.canonical_sha256_bytes(d_r3m2b["doc_x"]), rd.canonical_sha256_bytes(d_r3m2b["doc_y"])
    rep_m2b = str(m_r3m2b["report_text"]) + " eval 94/100 and held-out 94/100."
    rep_m2b_b = rep_m2b.encode("utf-8")
    px = rep_m2b_b.index(b"eval 94/100")
    py = rep_m2b_b.index(b"held-out 94/100")
    m_r3m2b["report_text"] = rep_m2b
    m_r3m2b["sources_gathered"] = ["doc_a", "doc_b", "doc_c", "doc_x", "doc_y"]
    m_r3m2b["required_claim_ids"] = ["c1", "c2", "c3", "cx", "cy"]
    m_r3m2b["citations"].extend([
        {"claim_id": "cx", "claim_kind": "numeric", "start_byte": px, "end_byte": px + len(b"eval 94/100"), "doc_id": "doc_x", "url_or_path": "docs/x.txt", "snapshot_sha256": sx, "primary_excerpt_sha256": sx, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"},
        {"claim_id": "cy", "claim_kind": "numeric", "start_byte": py, "end_byte": py + len(b"held-out 94/100"), "doc_id": "doc_y", "url_or_path": "docs/y.txt", "snapshot_sha256": sy, "primary_excerpt_sha256": sy, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"},
    ])
    m_r3m2b["conflicts"] = [{"conflict_id": "cf_noop", "claim_topic": "accuracy", "evidence_a_doc_id": "doc_x", "evidence_b_doc_id": "doc_y", "status": "RESOLVED_BY_PRIMARY_PROOF", "resolution_method": "PRIMARY_PROOF_SUPERSEDES", "reported_in_unresolved_section": False, "proof_citation_id": "cx"}]
    res_r3m2b = rd.verify_research_dag(m_r3m2b, d_r3m2b)
    r3m2_codes = sorted(set(res_r3m2a["gate_reasons"]) | set(res_r3m2b["gate_reasons"]))
    _require("CONFLICT_TOPIC_UNBOUND" in res_r3m2a["gate_reasons"] and "CONFLICT_NO_OPPOSITION" in res_r3m2b["gate_reasons"], "R5_R3_M2", f"unexpected R3-M2 codes: {r3m2_codes}")
    _record("r3_m2_conflict_1word_or_topic_and_no_opposition_must_fail", False, res_r3m2a["passed"] or res_r3m2b["passed"], r3m2_codes, "1-word OR conflict topic & non-opposing evidence rejected")

    # R3-M3: spelled "one", ordinals ("first", "second"), and multipliers ("twice") rejected on snippets & uncited report
    r3m3_codes: set[str] = set()
    r3m3_any_pass = False
    for bad_snip in ("one fatal error occurred", "first trial failed", "twice daily"):
        sb = bad_snip.encode("utf-8")
        ssha = rd.canonical_sha256_bytes(sb)
        sp_m3 = rd.CitationSpan(
            claim_id="cm3", start_byte=0, end_byte=len(sb), doc_id="dm3", url_or_path="https://example.org/m3",
            snapshot_sha256=ssha, primary_excerpt_sha256=ssha,
            source_tier="search_snippet", oracle_class="anchor", novelty_tag="N0", claim_kind="factual",
        )
        try:
            sp_m3.verify_against_bytes(sb, sb)
            r3m3_any_pass = True
        except rd.ResearchDagError as exc:
            r3m3_codes.add(exc.code)
    m_r3m3, d_r3m3 = trd._build_valid_bundle()
    m_r3m3["report_text"] = str(m_r3m3["report_text"]) + " One fatal error occurred."
    res_r3m3 = rd.verify_research_dag(m_r3m3, d_r3m3)
    r3m3_any_pass = r3m3_any_pass or res_r3m3["passed"]
    r3m3_codes.update(res_r3m3["gate_reasons"])
    _require(not r3m3_any_pass and {"SNIPPET_ONLY_NUMERIC_CLAIM", "UNCITED_NUMERIC_ASSERTION"} <= r3m3_codes, "R5_R3_M3", f"unexpected R3-M3 codes: {sorted(r3m3_codes)}")
    _record("r3_m3_spelled_one_and_ordinals_must_fail", False, r3m3_any_pass, sorted(r3m3_codes), "spelled one, ordinals, & multipliers rejected on snippet/report")

    # R3-M4: git env GIT_DIR/GIT_WORK_TREE & .git/config showUntrackedFiles=no cannot hide dirty files
    with tempfile.TemporaryDirectory() as td:
        g_m4 = Path(td)
        (g_m4 / "spec.lean").write_text("theorem ok : True := True.intro\n", encoding="utf-8", newline="\n")
        _run_git_isolated(["-C", str(g_m4), "init"])
        _run_git_isolated(["-C", str(g_m4), "config", "user.email", "test@example.org"])
        _run_git_isolated(["-C", str(g_m4), "config", "user.name", "Test"])
        _run_git_isolated(["-C", str(g_m4), "add", "spec.lean"])
        _run_git_isolated(["-C", str(g_m4), "commit", "-m", "init"])
        h_m4 = _run_git_isolated(["-C", str(g_m4), "rev-parse", "HEAD"], text=True).stdout.strip()
        with (g_m4 / ".git" / "config").open("a", encoding="utf-8", newline="\n") as cfg_fh:
            cfg_fh.write("[status]\n\tshowUntrackedFiles = no\n")
        (g_m4 / "evil_untracked.lean").write_text("axiom bad : False\n", encoding="utf-8", newline="\n")
        orig_git_dir = os.environ.get("GIT_DIR")
        orig_wt = os.environ.get("GIT_WORK_TREE")
        try:
            os.environ["GIT_DIR"] = str(g_m4 / "nonexistent_git_dir")
            os.environ["GIT_WORK_TREE"] = str(g_m4 / "nonexistent_wt")
            res_r3m4 = rd.verify_proof_harness_integrity(repo_root=g_m4, baseline_pins={"spec.lean": h_m4}, main_baseline_pins={"spec.lean": h_m4})
        finally:
            if orig_git_dir is None:
                os.environ.pop("GIT_DIR", None)
            else:
                os.environ["GIT_DIR"] = orig_git_dir
            if orig_wt is None:
                os.environ.pop("GIT_WORK_TREE", None)
            else:
                os.environ["GIT_WORK_TREE"] = orig_wt
        _require("REJUDGE_FROM_MAIN_TOCTOU_DRIFT" in res_r3m4["gate_reasons"], "R5_R3_M4", f"unexpected R3-M4 codes: {res_r3m4['gate_reasons']}")
        _record("r3_m4_git_env_and_local_config_bypass_must_fail", False, res_r3m4["passed"], res_r3m4["gate_reasons"], "GIT_* env & showUntrackedFiles=no isolation enforced")

    # R3-M5: distinct 1-to-1 LOW controls invariant (zero synthesized/reused booleans)
    seen_ids = {r["control_id"] for r in results}
    _require(len(seen_ids) == len(results), "R5_R3_M5_DUP", "duplicate R5 control_id")
    _record("r3_m5_distinct_low_controls_1to1_enforced", False, False, ["DISTINCT_1TO1_CLOSURE_VERIFIED"], "1-to-1 R1/R2/R3 closure control IDs verified without synthetic reuse")

    # R3-M6: PREREG binding rejects tampered required_r5_controls / budget_spec / mutation_gate
    prereg_real, _ = _load_and_verify_prereg()
    r3m6_codes: set[str] = set()
    r3m6_any_pass = False
    for mut_fn in (
        lambda p: {**p, "required_r5_controls": [*p["required_r5_controls"], "missing_r5_ctrl"]},
        lambda p: {**p, "budget_spec": {**p["budget_spec"], "max_step_ceiling": 99}},
        lambda p: {**p, "mutation_gate": {**p["mutation_gate"], "max_mutants": 5}},
    ):
        try:
            _verify_prereg_bindings(mut_fn(prereg_real), {r["control_id"]: r for r in results})
            r3m6_any_pass = True
        except S201CheckError as exc:
            r3m6_codes.add(exc.code)
    _require(not r3m6_any_pass and len(r3m6_codes) > 0, "R5_R3_M6", f"unexpected R3-M6 codes: {sorted(r3m6_codes)}")
    _record("r3_m6_prereg_unbound_tamper_must_fail", False, r3m6_any_pass, sorted(r3m6_codes), "tampered PREREG controls/budget/mutation gate rejected")

    # R3-M7: subprocess.CalledProcessError caught cleanly by main() with FAIL: stderr
    orig_loader = globals()["_load_and_verify_prereg"]
    err_buf = io.StringIO()
    def _failing_loader() -> tuple[dict[str, Any], str]:
        _run_git_isolated(["--invalid-s201-flag"], text=True)
        return {}, ""
    globals()["_load_and_verify_prereg"] = _failing_loader
    try:
        with contextlib.redirect_stderr(err_buf):
            rc_m7 = main(["--check", str(TRACK_DIR / VERDICT_FILENAME)])
    finally:
        globals()["_load_and_verify_prereg"] = orig_loader
    err_txt = err_buf.getvalue()
    _require(rc_m7 == 1 and err_txt.startswith("FAIL: ") and "Traceback" not in err_txt, "R5_R3_M7", f"rc={rc_m7} err={err_txt!r}")
    _record("r3_m7_subprocess_called_process_error_caught_cleanly", False, rc_m7 == 0, ["CALLED_PROCESS_ERROR_CAUGHT"], "CalledProcessError handled with structured FAIL stderr")

    # R4-H1: contractions (both dirs, straight & curly), Cyrillic/Greek homoglyphs, & \n-split / Q&A negation
    r4h1_codes: set[str] = set()
    r4h1_any_pass = False
    for bad_c, bad_e, kind, off in (
        ("the result is success", "the result isn't success", "factual", None),
        ("the result is success", "the result isn't success", "factual", (0, 24)),
        ("the result does pass", "the result doesn't pass", "factual", None),
        ("the result isn't success", "the result is success", "factual", None),
        ("the result is success", "the result isn\u2019t success", "factual", None),
        ("the result isn\u2019t success", "the result is success", "factual", None),
        ("the result is success", "the result is n\u043et success", "factual", None),
        ("treatment cures patient disease", "The treatment cures patient\nnot disease", "factual", None),
        ("the result is success", "The result is success? No.", "factual", None),
    ):
        cb, eb = bad_c.encode("utf-8"), bad_e.encode("utf-8")
        dsha = rd.canonical_sha256_bytes(eb)
        kw_off: dict[str, Any] = {}
        if off is not None:
            kw_off["primary_start_byte"] = off[0]
            kw_off["primary_end_byte"] = off[1]
            esha = rd.canonical_sha256_bytes(eb[off[0] : off[1]])
        else:
            esha = dsha
        sp_r4h1 = rd.CitationSpan(
            claim_id="cr4h1", start_byte=0, end_byte=len(cb), doc_id="dr4h1", url_or_path="docs/r4h1.txt",
            snapshot_sha256=dsha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind=kind, **kw_off,
        )
        try:
            sp_r4h1.verify_against_bytes(cb, eb)
            r4h1_any_pass = True
        except rd.ResearchDagError as exc:
            r4h1_codes.add(exc.code)
    _require(not r4h1_any_pass and {"CLAIM_EXCERPT_MISMATCH", "NON_ASCII_OR_CONTROL_CHAR"} <= r4h1_codes, "R5_R4_H1", f"unexpected R4-H1 codes: {sorted(r4h1_codes)}")
    _record("r4_h1_contraction_homoglyph_and_newline_negation_must_fail", False, r4h1_any_pass, sorted(r4h1_codes), "contractions, non-ASCII curly/homoglyphs, & \\n-split negation rejected")

    # R4-M1: agreeing conflict docs with incidental (run 1) vs (run 2) labels rejected
    m_r4m1, d_r4m1 = trd._build_valid_bundle()
    d_r4m1["doc_x"] = b"accuracy is 94/100 on eval (run 1)."
    d_r4m1["doc_y"] = b"accuracy is 94/100 on held-out eval (run 2)."
    sx_r4, sy_r4 = rd.canonical_sha256_bytes(d_r4m1["doc_x"]), rd.canonical_sha256_bytes(d_r4m1["doc_y"])
    rep_r4m1 = str(m_r4m1["report_text"]) + " eval 94/100 and held-out 94/100."
    rep_r4m1_b = rep_r4m1.encode("utf-8")
    px_r4, py_r4 = rep_r4m1_b.index(b"eval 94/100"), rep_r4m1_b.index(b"held-out 94/100")
    m_r4m1["report_text"] = rep_r4m1
    m_r4m1["sources_gathered"] = ["doc_a", "doc_b", "doc_c", "doc_x", "doc_y"]
    m_r4m1["required_claim_ids"] = ["c1", "c2", "c3", "cx", "cy"]
    m_r4m1["citations"].extend([
        {"claim_id": "cx", "claim_kind": "numeric", "start_byte": px_r4, "end_byte": px_r4 + len(b"eval 94/100"), "doc_id": "doc_x", "url_or_path": "docs/x.txt", "snapshot_sha256": sx_r4, "primary_excerpt_sha256": sx_r4, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"},
        {"claim_id": "cy", "claim_kind": "numeric", "start_byte": py_r4, "end_byte": py_r4 + len(b"held-out 94/100"), "doc_id": "doc_y", "url_or_path": "docs/y.txt", "snapshot_sha256": sy_r4, "primary_excerpt_sha256": sy_r4, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"},
    ])
    m_r4m1["conflicts"] = [{"conflict_id": "cf_run", "claim_topic": "accuracy", "evidence_a_doc_id": "doc_x", "evidence_b_doc_id": "doc_y", "status": "RESOLVED_BY_PRIMARY_PROOF", "resolution_method": "PRIMARY_PROOF_SUPERSEDES", "reported_in_unresolved_section": False, "proof_citation_id": "cx"}]
    res_r4m1 = rd.verify_research_dag(m_r4m1, d_r4m1)
    _require("CONFLICT_NO_OPPOSITION" in res_r4m1["gate_reasons"], "R5_R4_M1", f"unexpected R4-M1 codes: {res_r4m1['gate_reasons']}")
    _record("r4_m1_conflict_run_label_no_opposition_must_fail", False, res_r4m1["passed"], res_r4m1["gate_reasons"], "agreeing conflict docs with (run 1)/(run 2) rejected")

    # R4-M2: 1-char code arguments & variable identifiers bound strictly
    r4m2_codes: set[str] = set()
    r4m2_any_pass = False
    for bad_c, bad_e, kind in (
        ("fn_ok(x)", "fn_ok(y)", "code"),
        ("fn_ok(a, b, c)", "fn_ok(d, e, f)", "code"),
        ("x 94/100", "y 94/100", "numeric"),
    ):
        cb, eb = bad_c.encode("utf-8"), bad_e.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r4m2 = rd.CitationSpan(
            claim_id="cr4m2", start_byte=0, end_byte=len(cb), doc_id="dr4m2", url_or_path="docs/r4m2.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind=kind,
        )
        try:
            sp_r4m2.verify_against_bytes(cb, eb)
            r4m2_any_pass = True
        except rd.ResearchDagError as exc:
            r4m2_codes.add(exc.code)
    _require(not r4m2_any_pass and "CLAIM_EXCERPT_MISMATCH" in r4m2_codes, "R5_R4_M2", f"unexpected R4-M2 codes: {sorted(r4m2_codes)}")
    _record("r4_m2_one_char_code_arg_and_var_binding_must_fail", False, r4m2_any_pass, sorted(r4m2_codes), "1-char fn_ok(x) args & x 94/100 variables enforced")

    # R4-M3: Syriac & Thaana RTL Unicode scripts detected in check_rtl_bidi_safety
    r4m3_syr = rd.check_rtl_bidi_safety("<label>\u0710\u0720\u0722\u072c\u071d\u0713\u0710 7</label>")
    r4m3_tha = rd.check_rtl_bidi_safety("<label>\u0780\u0781\u0782\u0783 7</label>")
    r4m3_codes = sorted(set(r4m3_syr["gate_reasons"]) | set(r4m3_tha["gate_reasons"]))
    _require(
        not r4m3_syr["passed"] and not r4m3_tha["passed"]
        and "MISSING_DIR_RTL" in r4m3_syr["gate_reasons"]
        and "MISSING_DIR_RTL" in r4m3_tha["gate_reasons"],
        "R5_R4_M3", f"unexpected R4-M3 codes: {r4m3_codes}",
    )
    _record("r4_m3_syriac_thaana_rtl_detection_must_fail", False, r4m3_syr["passed"] or r4m3_tha["passed"], r4m3_codes, "Syriac & Thaana RTL scripts flagged when missing dir=rtl")

    # R5-H1: hidden Unicode / Cf codepoints in primary_docs & excerpts fail closed
    r5h1_codes: set[str] = set()
    r5h1_any_pass = False
    for bad_e, exp_c in (
        ("the result is n\u200bot success", "TROJAN_SOURCE_HIDDEN_UNICODE"),
        ("the result is n\u200fot success", "TROJAN_SOURCE_BIDI_CONTROL"),
        ("the result is n\u00adot success", "TROJAN_SOURCE_HIDDEN_UNICODE"),
        ("the result is n\u206aot success", "TROJAN_SOURCE_HIDDEN_UNICODE"),
    ):
        cb, eb = b"the result is success", bad_e.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r5h1 = rd.CitationSpan(
            claim_id="cr5h1", start_byte=0, end_byte=len(cb), doc_id="dr5h1", url_or_path="docs/r5h1.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind="factual",
        )
        try:
            sp_r5h1.verify_against_bytes(cb, eb)
            r5h1_any_pass = True
        except rd.ResearchDagError as exc:
            r5h1_codes.add(exc.code)
        r_rtl_h1 = rd.check_rtl_bidi_safety(bad_e)
        r5h1_any_pass = r5h1_any_pass or r_rtl_h1["passed"]
        r5h1_codes.update(r_rtl_h1["gate_reasons"])
    m_r5h1, d_r5h1 = trd._build_valid_bundle()
    d_r5h1["doc_x"] = "the result is n\u200bot success".encode("utf-8")
    sx_h1 = rd.canonical_sha256_bytes(d_r5h1["doc_x"])
    rep_h1 = str(m_r5h1["report_text"]) + " the result is success."
    pos_h1 = rep_h1.encode("utf-8").index(b"the result is success")
    m_r5h1["report_text"] = rep_h1
    m_r5h1["sources_gathered"] = ["doc_a", "doc_b", "doc_c", "doc_x"]
    m_r5h1["required_claim_ids"] = ["c1", "c2", "c3", "cx"]
    m_r5h1["citations"].append({"claim_id": "cx", "claim_kind": "factual", "start_byte": pos_h1, "end_byte": pos_h1 + 21, "doc_id": "doc_x", "url_or_path": "docs/x.txt", "snapshot_sha256": sx_h1, "primary_excerpt_sha256": sx_h1, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"})
    res_r5h1_dag = rd.verify_research_dag(m_r5h1, d_r5h1)
    r5h1_any_pass = r5h1_any_pass or res_r5h1_dag["passed"]
    r5h1_codes.update(res_r5h1_dag["gate_reasons"])
    _require(not r5h1_any_pass and {"NON_ASCII_OR_CONTROL_CHAR", "TROJAN_SOURCE_HIDDEN_UNICODE", "TROJAN_SOURCE_BIDI_CONTROL"} <= r5h1_codes, "R5_R5_H1", f"unexpected R5-H1 codes: {sorted(r5h1_codes)}")
    _record("r5_h1_primary_doc_and_excerpt_hidden_unicode_must_fail", False, r5h1_any_pass, sorted(r5h1_codes), "primary_docs/excerpt hidden Unicode & Cf codepoints rejected")

    # R5-H2: strict ASCII allowlist & RTL script allowlist reject fullwidth/math-bold/small-caps/Greek/Armenian
    r5h2_codes: set[str] = set()
    r5h2_any_pass = False
    for bad_e in (
        "the result is \uff4e\uff4f\uff54 success",
        "the result is \U0001d427\U0001d428\U0001d42d success",
        "the result is \u0274\u1d0f\u1d1b success",
        "the result is \u039d\u03bf\u03c4 success",
        "the result is n\u0578t success",
    ):
        cb, eb = b"the result is success", bad_e.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r5h2 = rd.CitationSpan(
            claim_id="cr5h2", start_byte=0, end_byte=len(cb), doc_id="dr5h2", url_or_path="docs/r5h2.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind="factual",
        )
        try:
            sp_r5h2.verify_against_bytes(cb, eb)
            r5h2_any_pass = True
        except rd.ResearchDagError as exc:
            r5h2_codes.add(exc.code)
        r_rtl_h2 = rd.check_rtl_bidi_safety(bad_e)
        r5h2_any_pass = r5h2_any_pass or r_rtl_h2["passed"]
        r5h2_codes.update(r_rtl_h2["gate_reasons"])
    m_r5h2, d_r5h2 = trd._build_valid_bundle()
    d_r5h2["doc_uncited"] = "the result is \uff4e\uff4f\uff54 success".encode("utf-8")
    res_r5h2_dag = rd.verify_research_dag(m_r5h2, d_r5h2)
    r5h2_any_pass = r5h2_any_pass or res_r5h2_dag["passed"]
    r5h2_codes.update(res_r5h2_dag["gate_reasons"])
    _require(not r5h2_any_pass and {"NON_ASCII_OR_CONTROL_CHAR", "DISALLOWED_NON_RTL_CHAR"} <= r5h2_codes, "R5_R5_H2", f"unexpected R5-H2 codes: {sorted(r5h2_codes)}")
    _record("r5_h2_nfkc_and_small_cap_confusables_must_fail", False, r5h2_any_pass, sorted(r5h2_codes), "fullwidth, math-bold, small-caps, & mixed-script confusables rejected")

    # R5-M1: 1-char variable "a" retained in a=94/100 and a 94/100
    r5m1_codes: set[str] = set()
    r5m1_any_pass = False
    for bad_c, bad_e in (("a 94/100", "b 94/100"), ("a=94/100", "b=94/100"), ("Accuracy a=94/100 on eval", "Accuracy b=94/100 on eval")):
        cb, eb = bad_c.encode("utf-8"), bad_e.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r5m1 = rd.CitationSpan(
            claim_id="cr5m1", start_byte=0, end_byte=len(cb), doc_id="dr5m1", url_or_path="docs/r5m1.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind="numeric",
        )
        try:
            sp_r5m1.verify_against_bytes(cb, eb)
            r5m1_any_pass = True
        except rd.ResearchDagError as exc:
            r5m1_codes.add(exc.code)
    _require(not r5m1_any_pass and "CLAIM_EXCERPT_MISMATCH" in r5m1_codes, "R5_R5_M1", f"unexpected R5-M1 codes: {sorted(r5m1_codes)}")
    _record("r5_m1_one_char_var_a_numeric_binding_must_fail", False, r5m1_any_pass, sorted(r5m1_codes), "1-char variable a=94/100 and a 94/100 bound strictly")

    # R5-M2: multiline / newline-split function call arguments bound strictly
    r5m2_codes: set[str] = set()
    r5m2_any_pass = False
    for bad_c, bad_e in (("fn_ok(\nx)", "fn_ok(\ny)"), ("fn_ok(\nthe)", "fn_ok(\nand)")):
        cb, eb = bad_c.encode("utf-8"), bad_e.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r5m2 = rd.CitationSpan(
            claim_id="cr5m2", start_byte=0, end_byte=len(cb), doc_id="dr5m2", url_or_path="docs/r5m2.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind="code",
        )
        try:
            sp_r5m2.verify_against_bytes(cb, eb)
            r5m2_any_pass = True
        except rd.ResearchDagError as exc:
            r5m2_codes.add(exc.code)
    _require(not r5m2_any_pass and "CLAIM_EXCERPT_MISMATCH" in r5m2_codes, "R5_R5_M2", f"unexpected R5-M2 codes: {sorted(r5m2_codes)}")
    _record("r5_m2_multiline_call_arg_binding_must_fail", False, r5m2_any_pass, sorted(r5m2_codes), "newline-split fn_ok(\\nx) call arguments bound strictly")

    # R5-M3: snake_case run_1/run_2 labels stripped in conflict opposition
    m_r5m3, d_r5m3 = trd._build_valid_bundle()
    d_r5m3["doc_x"] = b"accuracy is 94/100 (run_1)."
    d_r5m3["doc_y"] = b"eval accuracy is 94/100 (run_2)."
    sx_m3, sy_m3 = rd.canonical_sha256_bytes(d_r5m3["doc_x"]), rd.canonical_sha256_bytes(d_r5m3["doc_y"])
    rep_m3 = str(m_r5m3["report_text"]) + " accuracy 94/100 and eval accuracy 94/100."
    rep_m3_b = rep_m3.encode("utf-8")
    px_m3, py_m3 = rep_m3_b.index(b"accuracy 94/100"), rep_m3_b.index(b"eval accuracy 94/100")
    m_r5m3["report_text"] = rep_m3
    m_r5m3["sources_gathered"] = ["doc_a", "doc_b", "doc_c", "doc_x", "doc_y"]
    m_r5m3["required_claim_ids"] = ["c1", "c2", "c3", "cx", "cy"]
    m_r5m3["citations"].extend([
        {"claim_id": "cx", "claim_kind": "numeric", "start_byte": px_m3, "end_byte": px_m3 + len(b"accuracy 94/100"), "doc_id": "doc_x", "url_or_path": "docs/x.txt", "snapshot_sha256": sx_m3, "primary_excerpt_sha256": sx_m3, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"},
        {"claim_id": "cy", "claim_kind": "numeric", "start_byte": py_m3, "end_byte": py_m3 + len(b"eval accuracy 94/100"), "doc_id": "doc_y", "url_or_path": "docs/y.txt", "snapshot_sha256": sy_m3, "primary_excerpt_sha256": sy_m3, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"},
    ])
    m_r5m3["conflicts"] = [{"conflict_id": "cf_run_sc", "claim_topic": "accuracy", "evidence_a_doc_id": "doc_x", "evidence_b_doc_id": "doc_y", "status": "RESOLVED_BY_PRIMARY_PROOF", "resolution_method": "PRIMARY_PROOF_SUPERSEDES", "reported_in_unresolved_section": False, "proof_citation_id": "cx"}]
    res_r5m3 = rd.verify_research_dag(m_r5m3, d_r5m3)
    _require("CONFLICT_NO_OPPOSITION" in res_r5m3["gate_reasons"], "R5_R5_M3", f"unexpected R5-M3 codes: {res_r5m3['gate_reasons']}")
    _record("r5_m3_snake_case_run_label_no_opposition_must_fail", False, res_r5m3["passed"], res_r5m3["gate_reasons"], "agreeing conflict docs with run_1/run_2 rejected")

    # R5-M4: whole-doc ungrounded fallback in _conflict_evidence_opposes removed
    r5m4_opp_q = rd._conflict_evidence_opposes(
        b"accuracy is 94/100. Recall appendix: latency 12 ms.",
        b"accuracy is 94/100. Recall appendix: latency 99 ms.",
        topic="accuracy recall",
    )
    r5m4_opp_v = rd._conflict_evidence_opposes(
        b"accuracy is 94/100 on eval.",
        b"accuracy is high. eval was run at 99 fps.",
        topic="accuracy eval",
    )
    _require(not r5m4_opp_q and not r5m4_opp_v, "R5_R5_M4", f"ungrounded conflict fallback returned True: q={r5m4_opp_q} v={r5m4_opp_v}")
    _record("r5_m4_whole_doc_ungrounded_conflict_fallback_must_fail", False, r5m4_opp_q or r5m4_opp_v, ["CONFLICT_NO_OPPOSITION"], "whole-doc ungrounded conflict fallback rejected")

    # R5-M5: exotic apostrophes & space-split contractions normalized in both directions
    r5m5_codes: set[str] = set()
    r5m5_any_pass = False
    for bad_c, bad_e in (
        ("the result is success", "the result isn`t success"),
        ("the result is success", "the result isn\u00b4t success"),
        ("the result is success", "the result isn\uff07t success"),
        ("the result is success", "the result isn\u201bt success"),
        ("the result is success", "the result isn\u02b9t success"),
        ("the result is success", "the result isn t success"),
        ("the result does pass", "the result doesn t pass"),
    ):
        cb, eb = bad_c.encode("utf-8"), bad_e.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r5m5 = rd.CitationSpan(
            claim_id="cr5m5", start_byte=0, end_byte=len(cb), doc_id="dr5m5", url_or_path="docs/r5m5.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind="factual",
        )
        try:
            sp_r5m5.verify_against_bytes(cb, eb)
            r5m5_any_pass = True
        except rd.ResearchDagError as exc:
            r5m5_codes.add(exc.code)
    _require(not r5m5_any_pass and {"CLAIM_EXCERPT_MISMATCH", "NON_ASCII_OR_CONTROL_CHAR"} <= r5m5_codes, "R5_R5_M5", f"unexpected R5-M5 codes: {sorted(r5m5_codes)}")
    _record("r5_m5_exotic_apostrophe_and_space_contraction_must_fail", False, r5m5_any_pass, sorted(r5m5_codes), "backtick/acute/fullwidth apostrophes & space-split contractions rejected")

    # R6-H1: combining marks (Mn/Mc/Me), NFKD-on-ASCII, CGJ U+034F, blank spoofs (U+2800/U+3164/etc.), mixed ASCII+non-ASCII Latin, & metadata fail closed
    r6h1_codes: set[str] = set()
    r6h1_any_pass = False
    for bad_e, _exp_c in (
        ("the result is n\u0307ot success", "CONFUSABLE_OR_COMBINING_MARK"),
        ("the result is no\u0308t success", "CONFUSABLE_OR_COMBINING_MARK"),
        ("the result is n\u0336ot success", "CONFUSABLE_OR_COMBINING_MARK"),
        ("the result is \u019eot success", "CONFUSABLE_OR_COMBINING_MARK"),
        ("the result is n\u034fot success", "TROJAN_SOURCE_HIDDEN_UNICODE"),
        ("the result is n\u2800ot success", "TROJAN_SOURCE_HIDDEN_UNICODE"),
        ("the result is n\u3164ot success", "TROJAN_SOURCE_HIDDEN_UNICODE"),
    ):
        cb, eb = b"the result is success", bad_e.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r6h1 = rd.CitationSpan(
            claim_id="cr6h1", start_byte=0, end_byte=len(cb), doc_id="dr6h1", url_or_path="docs/r6h1.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind="factual",
        )
        try:
            sp_r6h1.verify_against_bytes(cb, eb)
            r6h1_any_pass = True
        except rd.ResearchDagError as exc:
            r6h1_codes.add(exc.code)
        r_rtl_r6 = rd.check_rtl_bidi_safety(bad_e)
        r6h1_any_pass = r6h1_any_pass or r_rtl_r6["passed"]
        r6h1_codes.update(r_rtl_r6["gate_reasons"])
    for bad_tok in ("n\u0307ot", "n\u034fot", "n\u2800ot", "\u019eot"):
        m_r6h1, d_r6h1 = trd._build_valid_bundle()
        d_r6h1["doc_x"] = f"the result is {bad_tok} success".encode("utf-8")
        sx_r6 = rd.canonical_sha256_bytes(d_r6h1["doc_x"])
        rep_r6 = str(m_r6h1["report_text"]) + " the result is success."
        pos_r6 = rep_r6.encode("utf-8").index(b"the result is success")
        m_r6h1["report_text"] = rep_r6
        m_r6h1["sources_gathered"] = ["doc_a", "doc_b", "doc_c", "doc_x"]
        m_r6h1["required_claim_ids"] = ["c1", "c2", "c3", "cx"]
        m_r6h1["citations"].append({"claim_id": "cx", "claim_kind": "factual", "start_byte": pos_r6, "end_byte": pos_r6 + 21, "doc_id": "doc_x", "url_or_path": "docs/r6x.txt", "snapshot_sha256": sx_r6, "primary_excerpt_sha256": sx_r6, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"})
        res_r6_dag = rd.verify_research_dag(m_r6h1, d_r6h1)
        r6h1_any_pass = r6h1_any_pass or res_r6_dag["passed"]
        r6h1_codes.update(res_r6_dag["gate_reasons"])
    m_r6_meta, d_r6_meta = trd._build_valid_bundle()
    m_r6_meta["tracks"][0]["scope"] = "acc\u202euracy"
    m_r6_meta["reflection"]["knowledge_gaps"] = ["gap n\u0307ot"]
    res_r6_meta = rd.verify_research_dag(m_r6_meta, d_r6_meta)
    r6h1_any_pass = r6h1_any_pass or res_r6_meta["passed"]
    r6h1_codes.update(res_r6_meta["gate_reasons"])
    r_rtl_bidi = rd.check_rtl_bidi_safety("acc\u202euracy")
    r6h1_any_pass = r6h1_any_pass or r_rtl_bidi["passed"]
    r6h1_codes.update(r_rtl_bidi["gate_reasons"])
    _require(
        not r6h1_any_pass and {"NON_ASCII_OR_CONTROL_CHAR", "CONFUSABLE_OR_COMBINING_MARK", "TROJAN_SOURCE_HIDDEN_UNICODE", "TROJAN_SOURCE_BIDI_OVERRIDE"} <= r6h1_codes,
        "R6_H1",
        f"unexpected R6-H1 codes: {sorted(r6h1_codes)}",
    )
    _record("r6_h1_combining_cgj_blank_mixed_ascii_must_fail", False, r6h1_any_pass, sorted(r6h1_codes), "combining marks, CGJ U+034F, U+2800/U+3164 blanks, \\u019eot, & metadata hidden/confusable Unicode rejected")

    # R6-M1: symbolic 1-char variable "a" preserved across all algebraic/label contexts
    r6m1_codes: set[str] = set()
    r6m1_any_pass = False
    for bad_c, bad_e in (
        ("a: 94/100", "b: 94/100"),
        ("a/100", "b/100"),
        ("a+1=94/100", "b+1=94/100"),
        ("a+1 = 94", "b+1 = 94"),
        ("a, b 94/100", "c, b 94/100"),
    ):
        cb, eb = bad_c.encode("utf-8"), bad_e.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r6m1 = rd.CitationSpan(
            claim_id="cr6m1", start_byte=0, end_byte=len(cb), doc_id="dr6m1", url_or_path="docs/r6m1.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind="numeric",
        )
        try:
            sp_r6m1.verify_against_bytes(cb, eb)
            r6m1_any_pass = True
        except rd.ResearchDagError as exc:
            r6m1_codes.add(exc.code)
    m_r6m1, d_r6m1 = trd._build_valid_bundle()
    d_r6m1["doc_x"] = b"b: 94/100"
    sx_m1 = rd.canonical_sha256_bytes(d_r6m1["doc_x"])
    rep_m1 = str(m_r6m1["report_text"]) + " a: 94/100."
    pos_m1 = rep_m1.encode("utf-8").index(b"a: 94/100")
    m_r6m1["report_text"] = rep_m1
    m_r6m1["sources_gathered"] = ["doc_a", "doc_b", "doc_c", "doc_x"]
    m_r6m1["required_claim_ids"] = ["c1", "c2", "c3", "cx"]
    m_r6m1["citations"].append({"claim_id": "cx", "claim_kind": "numeric", "start_byte": pos_m1, "end_byte": pos_m1 + 9, "doc_id": "doc_x", "url_or_path": "docs/r6m1d.txt", "snapshot_sha256": sx_m1, "primary_excerpt_sha256": sx_m1, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"})
    res_r6m1 = rd.verify_research_dag(m_r6m1, d_r6m1)
    r6m1_any_pass = r6m1_any_pass or res_r6m1["passed"]
    r6m1_codes.update(res_r6m1["gate_reasons"])
    _require(not r6m1_any_pass and "CLAIM_EXCERPT_MISMATCH" in r6m1_codes, "R6_M1", f"unexpected R6-M1 codes: {sorted(r6m1_codes)}")
    _record("r6_m1_one_char_var_a_symbolic_contexts_must_fail", False, r6m1_any_pass, sorted(r6m1_codes), "1-char variable a preserved in a: 94/100, a/100, a+1=94/100, a+1 = 94, a, b 94/100")

    # R6-M2 & R6-L13: negated short follow-up replies & newline-no-punct sentence splits
    r6m2_codes: set[str] = set()
    r6m2_any_pass = False
    for bad_e in (
        "The result is success. Not really.",
        "The result is success. Not always.",
        "The result is success. Not necessarily.",
        "The result is success. Not quite.",
        "The result is success\nNot really.",
    ):
        cb, eb = b"the result is success", bad_e.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r6m2 = rd.CitationSpan(
            claim_id="cr6m2", start_byte=0, end_byte=len(cb), doc_id="dr6m2", url_or_path="docs/r6m2.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind="factual",
        )
        try:
            sp_r6m2.verify_against_bytes(cb, eb)
            r6m2_any_pass = True
        except rd.ResearchDagError as exc:
            r6m2_codes.add(exc.code)
    m_r6m2, d_r6m2 = trd._build_valid_bundle()
    d_r6m2["doc_x"] = b"The result is success. Not really."
    sx_m2 = rd.canonical_sha256_bytes(d_r6m2["doc_x"])
    rep_m2 = str(m_r6m2["report_text"]) + " the result is success."
    pos_m2 = rep_m2.encode("utf-8").index(b"the result is success")
    m_r6m2["report_text"] = rep_m2
    m_r6m2["sources_gathered"] = ["doc_a", "doc_b", "doc_c", "doc_x"]
    m_r6m2["required_claim_ids"] = ["c1", "c2", "c3", "cx"]
    m_r6m2["citations"].append({"claim_id": "cx", "claim_kind": "factual", "start_byte": pos_m2, "end_byte": pos_m2 + 21, "doc_id": "doc_x", "url_or_path": "docs/r6m2d.txt", "snapshot_sha256": sx_m2, "primary_excerpt_sha256": sx_m2, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"})
    res_r6m2 = rd.verify_research_dag(m_r6m2, d_r6m2)
    r6m2_any_pass = r6m2_any_pass or res_r6m2["passed"]
    r6m2_codes.update(res_r6m2["gate_reasons"])
    nl_opp = rd._conflict_evidence_opposes(
        b"accuracy is 94/100\nRecall appendix: latency 12 ms",
        b"accuracy is 94/100\nRecall appendix: latency 99 ms",
        topic="accuracy recall",
    )
    r6m2_any_pass = r6m2_any_pass or nl_opp
    _require(not r6m2_any_pass and "CLAIM_EXCERPT_MISMATCH" in r6m2_codes, "R6_M2", f"unexpected R6-M2 codes: {sorted(r6m2_codes)} nl_opp={nl_opp}")
    _record("r6_m2_short_negated_reply_and_nl_split_must_fail", False, r6m2_any_pass, sorted(r6m2_codes), "short negated replies (Not really/always/necessarily/quite) & \\n-no-punct splits rejected")

    # R7-H1: strict printable-ASCII allowlist (0x20..0x7E + \n\r\t) closes Co/Cn/U+FFFC/controls in DAG,
    # while dedicated RTL script allowlist in check_rtl_bidi_safety rejects Co/Cn/U+FFFC/non-RTL scripts
    r7h1_codes: set[str] = set()
    r7h1_any_pass = False
    for bad_tok in ("n\ue000ot", "n\u2065ot", "n\u0378ot", "n\ufffcot", "n\x07ot", "n\x7fot"):
        cb, eb = b"the result is success", f"the result is {bad_tok} success".encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r7 = rd.CitationSpan(
            claim_id="cr7h1", start_byte=0, end_byte=len(cb), doc_id="dr7h1", url_or_path="docs/r7h1.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind="factual",
        )
        try:
            sp_r7.verify_against_bytes(cb, eb)
            r7h1_any_pass = True
        except rd.ResearchDagError as exc:
            r7h1_codes.add(exc.code)
        m_r7d, d_r7d = trd._build_valid_bundle()
        d_r7d["doc_x"] = eb
        sx7 = rd.canonical_sha256_bytes(eb)
        rep7 = str(m_r7d["report_text"]) + " the result is success."
        pos7 = rep7.encode("utf-8").index(b"the result is success")
        m_r7d["report_text"] = rep7
        m_r7d["sources_gathered"] = ["doc_a", "doc_b", "doc_c", "doc_x"]
        m_r7d["required_claim_ids"] = ["c1", "c2", "c3", "cx"]
        m_r7d["citations"].append({"claim_id": "cx", "claim_kind": "factual", "start_byte": pos7, "end_byte": pos7 + 21, "doc_id": "doc_x", "url_or_path": "docs/r7d.txt", "snapshot_sha256": sx7, "primary_excerpt_sha256": sx7, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"})
        res_r7d = rd.verify_research_dag(m_r7d, d_r7d)
        r7h1_any_pass = r7h1_any_pass or res_r7d["passed"]
        r7h1_codes.update(res_r7d["gate_reasons"])
    for rtl_bad in ("x\ue000y", "x\u2065y", "x\ufffcy", "x\u0430y", "x\u060ey"):
        r_r7_rtl = rd.check_rtl_bidi_safety(rtl_bad)
        r7h1_any_pass = r7h1_any_pass or r_r7_rtl["passed"]
        r7h1_codes.update(r_r7_rtl["gate_reasons"])
    _require(
        not r7h1_any_pass and {"NON_ASCII_OR_CONTROL_CHAR", "TROJAN_SOURCE_HIDDEN_UNICODE", "DISALLOWED_NON_RTL_CHAR"} <= r7h1_codes,
        "R7_H1",
        f"unexpected R7-H1 codes: {sorted(r7h1_codes)}",
    )
    _record("r7_h1_strict_ascii_allowlist_pua_unassigned_objrepl_must_fail", False, r7h1_any_pass, sorted(r7h1_codes), "strict printable-ASCII allowlist (0x20..0x7E + \\n\\r\\t) & RTL allowlist close U+E000/U+2065/U+0378/U+FFFC")

    # R7-M1: intervening filler sentence ("Indeed. Not really.") and "By no means." / "No way." fail closed
    r7m1_codes: set[str] = set()
    r7m1_any_pass = False
    for bad_e in (
        "The result is success. Indeed. Not really.",
        "The result is success. By no means.",
        "The result is success. Indeed. By no means.",
        "The result is success. No way.",
    ):
        cb, eb = b"the result is success", bad_e.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r7m1 = rd.CitationSpan(
            claim_id="cr7m1", start_byte=0, end_byte=len(cb), doc_id="dr7m1", url_or_path="docs/r7m1.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind="factual",
        )
        try:
            sp_r7m1.verify_against_bytes(cb, eb)
            r7m1_any_pass = True
        except rd.ResearchDagError as exc:
            r7m1_codes.add(exc.code)
        m_r7m1, d_r7m1 = trd._build_valid_bundle()
        d_r7m1["doc_x"] = eb
        sx_r7m1 = rd.canonical_sha256_bytes(eb)
        rep_r7m1 = str(m_r7m1["report_text"]) + " the result is success."
        pos_r7m1 = rep_r7m1.encode("utf-8").index(b"the result is success")
        m_r7m1["report_text"] = rep_r7m1
        m_r7m1["sources_gathered"] = ["doc_a", "doc_b", "doc_c", "doc_x"]
        m_r7m1["required_claim_ids"] = ["c1", "c2", "c3", "cx"]
        m_r7m1["citations"].append({"claim_id": "cx", "claim_kind": "factual", "start_byte": pos_r7m1, "end_byte": pos_r7m1 + 21, "doc_id": "doc_x", "url_or_path": "docs/r7m1d.txt", "snapshot_sha256": sx_r7m1, "primary_excerpt_sha256": sx_r7m1, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"})
        res_r7m1 = rd.verify_research_dag(m_r7m1, d_r7m1)
        r7m1_any_pass = r7m1_any_pass or res_r7m1["passed"]
        r7m1_codes.update(res_r7m1["gate_reasons"])
    _require(not r7m1_any_pass and "CLAIM_EXCERPT_MISMATCH" in r7m1_codes, "R7_M1", f"unexpected R7-M1 codes: {sorted(r7m1_codes)}")
    _record("r7_m1_intervening_filler_and_by_no_means_retraction_must_fail", False, r7m1_any_pass, sorted(r7m1_codes), "multi-sentence filler (Indeed. Not really.) & By no means. retractions rejected")

    # R7-M2: subscripted 1-char variable a[0] = 94/100 preserved strictly
    r7m2_codes: set[str] = set()
    r7m2_any_pass = False
    for bad_c, bad_e in (
        ("a[0] = 94/100", "b[0] = 94/100"),
        ("a[0] 94/100", "b[0] 94/100"),
        ("a[0] = 94/100", "a[1] = 94/100"),
    ):
        cb, eb = bad_c.encode("utf-8"), bad_e.encode("utf-8")
        esha = rd.canonical_sha256_bytes(eb)
        sp_r7m2 = rd.CitationSpan(
            claim_id="cr7m2", start_byte=0, end_byte=len(cb), doc_id="dr7m2", url_or_path="docs/r7m2.txt",
            snapshot_sha256=esha, primary_excerpt_sha256=esha,
            source_tier="primary_code_or_paper", oracle_class="exact", novelty_tag="N1", claim_kind="numeric",
        )
        try:
            sp_r7m2.verify_against_bytes(cb, eb)
            r7m2_any_pass = True
        except rd.ResearchDagError as exc:
            r7m2_codes.add(exc.code)
    m_r7m2, d_r7m2 = trd._build_valid_bundle()
    d_r7m2["doc_x"] = b"b[0] = 94/100"
    sx_r7m2 = rd.canonical_sha256_bytes(d_r7m2["doc_x"])
    rep_r7m2 = str(m_r7m2["report_text"]) + " a[0] = 94/100."
    pos_r7m2 = rep_r7m2.encode("utf-8").index(b"a[0] = 94/100")
    m_r7m2["report_text"] = rep_r7m2
    m_r7m2["sources_gathered"] = ["doc_a", "doc_b", "doc_c", "doc_x"]
    m_r7m2["required_claim_ids"] = ["c1", "c2", "c3", "cx"]
    m_r7m2["citations"].append({"claim_id": "cx", "claim_kind": "numeric", "start_byte": pos_r7m2, "end_byte": pos_r7m2 + len(b"a[0] = 94/100"), "doc_id": "doc_x", "url_or_path": "docs/r7m2d.txt", "snapshot_sha256": sx_r7m2, "primary_excerpt_sha256": sx_r7m2, "source_tier": "primary_code_or_paper", "oracle_class": "exact", "novelty_tag": "N1"})
    res_r7m2 = rd.verify_research_dag(m_r7m2, d_r7m2)
    r7m2_any_pass = r7m2_any_pass or res_r7m2["passed"]
    r7m2_codes.update(res_r7m2["gate_reasons"])
    _require(not r7m2_any_pass and "CLAIM_EXCERPT_MISMATCH" in r7m2_codes, "R7_M2", f"unexpected R7-M2 codes: {sorted(r7m2_codes)}")
    _record("r7_m2_subscripted_var_a_bracket_indexing_must_fail", False, r7m2_any_pass, sorted(r7m2_codes), "subscripted 1-char variable a[0] = 94/100 bound strictly")

    # R7-M3: Lean proof text enforces strict printable-ASCII allowlist (catches sor\u200bry, PUA, Cn, U+FFFC)
    r7m3_codes: set[str] = set()
    r7m3_any_pass = False
    for bad_lean_src in (
        "theorem x : True := by sor\u200bry\n",
        "theorem x : True := by sor\ue000ry\n",
        "theorem x : True := by sor\u2065ry\n",
        "theorem x : True := by sor\ufffcry\n",
    ):
        res_r7m3 = rd.verify_proof_harness_integrity(spec_sources={"bad.lean": bad_lean_src})
        r7m3_any_pass = r7m3_any_pass or res_r7m3["passed"]
        r7m3_codes.update(res_r7m3["gate_reasons"])
    _require(not r7m3_any_pass and "NON_ASCII_OR_CONTROL_CHAR" in r7m3_codes, "R7_M3", f"unexpected R7-M3 codes: {sorted(r7m3_codes)}")
    _record("r7_m3_lean_strict_ascii_allowlist_hidden_unicode_must_fail", False, r7m3_any_pass, sorted(r7m3_codes), "Lean proof verification rejects sor\\u200bry & all non-ASCII/control chars")

    must_fail_total = sum(1 for r in results if r["expected_verdict"] == "FAIL")
    must_fail_caught = sum(1 for r in results if r["expected_verdict"] == "FAIL" and r["actual_verdict"] == "FAIL")
    pos_total = sum(1 for r in results if r["expected_verdict"] == "PASS")
    pos_passed = sum(1 for r in results if r["expected_verdict"] == "PASS" and r["actual_verdict"] == "PASS")

    return {
        "controls": results,
        "total_controls": len(results),
        "must_fail_caught": must_fail_caught,
        "must_fail_total": must_fail_total,
        "positive_passed": pos_passed,
        "positive_total": pos_total,
        "false_positives": pos_total - pos_passed,
        "all_controls_passed": must_fail_caught == must_fail_total and pos_passed == pos_total,
        "clean_dag_coverage_ratios": res_h["coverage_ratios"],
        "clean_dag_payload_sha256": res_h["payload_sha256"],
    }


def _run_unittest_suite() -> dict[str, Any]:
    suite = unittest.defaultTestLoader.loadTestsFromModule(trd)
    sink = io.StringIO()
    with contextlib.redirect_stdout(sink), contextlib.redirect_stderr(sink):
        runner = unittest.TextTestRunner(stream=sink, verbosity=0)
        res = runner.run(suite)
    _require(res.wasSuccessful(), "UNITTEST_FAILED", f"failures={len(res.failures)} errors={len(res.errors)}")
    _require(len(res.skipped) == 0, "UNITTEST_SKIPPED", f"skipped={len(res.skipped)}")
    return {
        "tests_run": res.testsRun,
        "failures": len(res.failures),
        "errors": len(res.errors),
        "skipped": len(res.skipped),
        "passed": True,
    }


def _inspect_upstream_readonly(prereg: dict[str, Any]) -> dict[str, Any]:
    rel = str(prereg["upstream_readonly_repo_rel"])
    expected_head = str(prereg["upstream_expected_head_sha"])
    upstream = TRACK_DIR.parent / rel
    ok_up, up_code, up_fd = rd._open_dir_nofollow(upstream)
    _require(ok_up and up_fd is not None, "UPSTREAM_SYMLINK_OR_MISSING", f"upstream repo check failed ({up_code}): {rel}")
    os.close(up_fd)

    head_proc = subprocess.run(
        ["git", "-c", "core.fsmonitor=false", "-c", "status.showUntrackedFiles=all", "-C", str(upstream), "rev-parse", "HEAD"],
        capture_output=True, text=True, check=False, env=rd._isolated_git_env(), timeout=10,
    )
    _require(head_proc.returncode == 0, "UPSTREAM_GIT_ERROR", "git rev-parse HEAD failed")
    actual_head = head_proc.stdout.strip()
    _require(hmac.compare_digest(actual_head, expected_head), "UPSTREAM_HEAD_MISMATCH", f"{actual_head} != {expected_head}")

    status_proc = subprocess.run(
        ["git", "-c", "core.fsmonitor=false", "-c", "status.showUntrackedFiles=all", "-C", str(upstream), "status", "--short"],
        capture_output=True, text=True, check=False, env=rd._isolated_git_env(), timeout=10,
    )
    _require(status_proc.returncode == 0, "UPSTREAM_GIT_STATUS_ERR", "git status failed")
    dirty_lines = [ln for ln in status_proc.stdout.splitlines() if ln.strip()]
    _require(len(dirty_lines) == 0, "UPSTREAM_DIRTY", f"upstream repo mutated: {dirty_lines}")

    targets = (
        "aletheia/cli.py",
        "aletheia/safety.py",
        "aletheia/lean_r13b.py",
        "aletheia/audit_check.py",
        "aletheia/installer.py",
        "adapters/claude-code/.claude-plugin/plugin.json",
        "adapters/codex/AGENTS.md",
        "adapters/cursor/.cursor/rules/aletheia-research.mdc",
    )
    verified_targets: dict[str, str] = {}
    for t in targets:
        raw = _read_regular_nofollow(upstream / t)
        verified_targets[t] = hashlib.sha256(raw).hexdigest()

    return {
        "repo_rel": rel,
        "head_sha": actual_head,
        "dirty_count": 0,
        "read_only_verified": True,
        "target_file_sha256s": verified_targets,
    }


def _collect_artifact_hashes() -> dict[str, str]:
    hashes: dict[str, str] = {}
    for name in PINNED_SOURCE_FILES:
        hashes[name] = hashlib.sha256(_read_regular_nofollow(TRACK_DIR / name)).hexdigest()
    return hashes


def _verify_prereg_bindings(prereg: dict[str, Any], by_id: dict[str, dict[str, Any]]) -> dict[str, Any]:
    _require(prereg.get("schema") == "aletheia.s201.prereg.v1", "PREREG_SCHEMA_MISMATCH", "unexpected prereg schema")
    _require(prereg.get("execution_mode") == "CPU_ONLY_PURE_STDLIB", "PREREG_MODE_MISMATCH", "unexpected execution_mode")
    req_controls = prereg.get("required_r5_controls")
    _require(isinstance(req_controls, list) and len(req_controls) > 0, "PREREG_R5_INVALID", "required_r5_controls must be non-empty list")
    for raw_cid in req_controls:
        _require(type(raw_cid) is str and raw_cid in by_id and by_id[raw_cid]["passed_control"], "PREREG_R5_UNBOUND", f"PREREG required control missing or failed: {raw_cid!r}")

    budget_spec = prereg.get("budget_spec")
    expected_budget = {
        "default_fan_out_min": rd.DEFAULT_FAN_OUT_MIN,
        "default_fan_out_max": rd.DEFAULT_FAN_OUT_MAX,
        "max_step_ceiling": rd.MAX_STEP_CEILING,
        "max_reflection_loops": rd.MAX_REFLECTION_LOOPS,
        "max_followup_passes": rd.MAX_FOLLOWUP_PASSES,
    }
    _require(isinstance(budget_spec, dict) and set(budget_spec.keys()) == set(expected_budget.keys()), "PREREG_BUDGET_INVALID", "budget_spec keys mismatch")
    for k, exp_v in expected_budget.items():
        actual_v = budget_spec.get(k)
        _require(type(actual_v) is int and actual_v == exp_v, "PREREG_BUDGET_MISMATCH", f"budget_spec.{k}={actual_v!r} != {exp_v!r}")

    mut_gate = prereg.get("mutation_gate")
    _require(isinstance(mut_gate, dict), "PREREG_MUTATION_INVALID", "mutation_gate must be object")
    _require(mut_gate.get("target") == "research_dag.py" and (TRACK_DIR / "research_dag.py").is_file(), "PREREG_MUTATION_TARGET", "mutation_gate.target mismatch")
    _require(type(mut_gate.get("max_mutants")) is int and mut_gate.get("max_mutants") == 0, "PREREG_MUTATION_MAX", "mutation_gate.max_mutants must be 0")
    _require(mut_gate.get("required_kill_rate_pct_exact") == "100", "PREREG_MUTATION_RATE", "mutation_gate.required_kill_rate_pct_exact must be '100'")
    return {
        "required_r5_count": len(req_controls),
        "budget_spec_bound": True,
        "mutation_gate_bound": True,
    }


def evaluate_s201_verdict(prereg: dict[str, Any], prereg_sha: str, artifact_hashes: dict[str, str]) -> dict[str, Any]:
    hygiene = _check_track_hygiene()
    r5 = _run_r5_controls()
    ut = _run_unittest_suite()
    upstream = _inspect_upstream_readonly(prereg)
    dag_self_test = rd._self_test_payload()
    _require(dag_self_test["passed"], "DAG_SELFTEST_FAILED", "research_dag self-test failed")

    by_id = {c["control_id"]: c for c in r5["controls"]}
    prereg_binding = _verify_prereg_bindings(prereg, by_id)
    kg_p244a = all(
        by_id[cid]["passed_control"]
        for cid in (
            "a_snippet_only_numeric_claim_must_fail",
            "b_silent_dropped_straggler_without_gap_handoff_must_fail",
            "c_unresolved_contradiction_marked_verified_must_fail",
            "d_step_budget_overflow_gt_12_must_fail",
            "h_clean_valid_multi_branch_dag_must_pass",
            "r1_h3_omitted_offset_bad_excerpt_sha_must_fail",
            "r1_h4_missing_or_empty_dag_fields_must_fail",
            "r1_h5_unicode_digits_and_code_syntax_snippet_must_fail",
            "r1_h6_conflict_nonexistent_proof_id_must_fail",
            "r1_m1_duplicate_ids_must_fail",
            "r1_m2_fan_out_policy_bypass_must_fail",
            "r1_m3_all_failed_and_handoff_track_escape_must_fail",
            "r1_l1_reverse_marker_utf8_and_claim_id_must_fail",
            "r1_l2_parse_strict_json_lone_cr_must_fail",
            "r1_l3_coverage_fractions_bool_and_oob_must_fail",
            "r2_h1_whole_doc_factual_content_binding_must_fail",
            "r2_h2_numeric_code_boundary_and_stopword_must_fail",
            "r2_m3_conflict_uncited_evidence_and_unbound_proof_must_fail",
            "r2_m5_unknown_keys_and_unexercised_harness_must_fail",
            "r2_m6_uncited_numeric_and_code_in_report_must_fail",
            "r2_m7_vulgar_fraction_spelled_and_import_return_must_fail",
            "r2_l6_git_dir_swap_toctou_and_url_scheme_must_fail",
            "r3_h1_whole_doc_negation_inversion_must_fail",
            "r3_h2_numeric_and_code_word_overlap_bypass_must_fail",
            "r3_m1_uncited_report_scope_and_numeric_code_scan_must_fail",
            "r3_m2_conflict_1word_or_topic_and_no_opposition_must_fail",
            "r3_m3_spelled_one_and_ordinals_must_fail",
            "r4_h1_contraction_homoglyph_and_newline_negation_must_fail",
            "r4_m1_conflict_run_label_no_opposition_must_fail",
            "r4_m2_one_char_code_arg_and_var_binding_must_fail",
            "r5_h2_nfkc_and_small_cap_confusables_must_fail",
            "r5_m1_one_char_var_a_numeric_binding_must_fail",
            "r5_m2_multiline_call_arg_binding_must_fail",
            "r5_m3_snake_case_run_label_no_opposition_must_fail",
            "r5_m4_whole_doc_ungrounded_conflict_fallback_must_fail",
            "r5_m5_exotic_apostrophe_and_space_contraction_must_fail",
            "r6_m1_one_char_var_a_symbolic_contexts_must_fail",
            "r6_m2_short_negated_reply_and_nl_split_must_fail",
            "r7_h1_strict_ascii_allowlist_pua_unassigned_objrepl_must_fail",
            "r7_m1_intervening_filler_and_by_no_means_retraction_must_fail",
            "r7_m2_subscripted_var_a_bracket_indexing_must_fail",
        )
    )
    kg_backfill_l3 = all(
        by_id[cid]["passed_control"]
        for cid in (
            "f_outside_guard_symlink_and_path_traversal_must_fail",
            "g_runner_strips_stripped_gate_tamper_must_fail",
            "r1_h1_runner_false_with_stripped_gate_must_fail",
            "r1_h7_outside_guard_ancestor_symlink_must_fail",
            "r1_m4_rejudge_none_root_and_40hex_pin_must_fail",
            "r1_m5_lean_lexer_and_expanded_tokens_must_fail",
            "r1_m6_read_nofollow_ancestor_symlink_must_fail",
            "r1_m7_strict_json_bool_int_mismatch_must_fail",
            "r1_m8_hostile_harness_subfield_types_must_fail",
            "r1_l5_strict_json_nested_bool_int_must_fail",
            "r1_l6_outside_guard_missing_vs_dot_rel_must_fail",
            "r2_h3_commit_pin_noncanonical_and_untracked_must_fail",
            "r2_m1_mixed_type_baseline_pin_keys_must_fail",
            "r2_m2_lean_custom_interp_grind_and_decide_config_must_fail",
            "r2_m4_spec_sources_missing_and_noncanonical_must_fail",
            "r2_l3_bounded_read_and_git_timeout_must_fail",
            "r2_l4_write_lf_atomic_cr_and_mkstemp_must_fail",
            "r2_l5_tampered_closure_summary_and_lakefile_anchor_must_fail",
            "r3_m4_git_env_and_local_config_bypass_must_fail",
            "r3_m5_distinct_low_controls_1to1_enforced",
            "r3_m6_prereg_unbound_tamper_must_fail",
            "r3_m7_subprocess_called_process_error_caught_cleanly",
            "r7_m3_lean_strict_ascii_allowlist_hidden_unicode_must_fail",
        )
    )
    kg_rtl = all(
        by_id[cid]["passed_control"]
        for cid in (
            "e_trojan_source_bidi_override_u202e_must_fail",
            "r1_h2_bidi_marks_and_balanced_isolates_must_fail",
            "r1_l4_rtl_em_px_and_unscoped_isolate_must_fail",
            "r2_l1_rtl_html_css_gaps_must_fail",
            "r2_l2_hidden_unicode_zw_vs_tags_must_fail",
            "r4_m3_syriac_thaana_rtl_detection_must_fail",
            "r5_h1_primary_doc_and_excerpt_hidden_unicode_must_fail",
            "r6_h1_combining_cgj_blank_mixed_ascii_must_fail",
            "r7_h1_strict_ascii_allowlist_pua_unassigned_objrepl_must_fail",
        )
    )
    kg_r5_all = (
        r5["all_controls_passed"]
        and r5["must_fail_caught"] == r5["must_fail_total"]
        and r5["must_fail_caught"] >= 71
        and ut["passed"]
        and ut["skipped"] == 0
    )

    r1_high_ids = (
        "r1_h1_runner_false_with_stripped_gate_must_fail",
        "r1_h2_bidi_marks_and_balanced_isolates_must_fail",
        "r1_h3_omitted_offset_bad_excerpt_sha_must_fail",
        "r1_h4_missing_or_empty_dag_fields_must_fail",
        "r1_h5_unicode_digits_and_code_syntax_snippet_must_fail",
        "r1_h6_conflict_nonexistent_proof_id_must_fail",
        "r1_h7_outside_guard_ancestor_symlink_must_fail",
    )
    r1_med_ids = (
        "r1_m1_duplicate_ids_must_fail",
        "r1_m2_fan_out_policy_bypass_must_fail",
        "r1_m3_all_failed_and_handoff_track_escape_must_fail",
        "r1_m4_rejudge_none_root_and_40hex_pin_must_fail",
        "r1_m5_lean_lexer_and_expanded_tokens_must_fail",
        "r1_m6_read_nofollow_ancestor_symlink_must_fail",
        "r1_m7_strict_json_bool_int_mismatch_must_fail",
        "r1_m8_hostile_harness_subfield_types_must_fail",
    )
    r1_low_ids = (
        "r1_l1_reverse_marker_utf8_and_claim_id_must_fail",
        "r1_l2_parse_strict_json_lone_cr_must_fail",
        "r1_l3_coverage_fractions_bool_and_oob_must_fail",
        "r1_l4_rtl_em_px_and_unscoped_isolate_must_fail",
        "r1_l5_strict_json_nested_bool_int_must_fail",
        "r1_l6_outside_guard_missing_vs_dot_rel_must_fail",
    )
    r2_high_ids = (
        "r2_h1_whole_doc_factual_content_binding_must_fail",
        "r2_h2_numeric_code_boundary_and_stopword_must_fail",
        "r2_h3_commit_pin_noncanonical_and_untracked_must_fail",
    )
    r2_med_ids = (
        "r2_m1_mixed_type_baseline_pin_keys_must_fail",
        "r2_m2_lean_custom_interp_grind_and_decide_config_must_fail",
        "r2_m3_conflict_uncited_evidence_and_unbound_proof_must_fail",
        "r2_m4_spec_sources_missing_and_noncanonical_must_fail",
        "r2_m5_unknown_keys_and_unexercised_harness_must_fail",
        "r2_m6_uncited_numeric_and_code_in_report_must_fail",
        "r2_m7_vulgar_fraction_spelled_and_import_return_must_fail",
    )
    r2_low_ids = (
        "r2_l1_rtl_html_css_gaps_must_fail",
        "r2_l2_hidden_unicode_zw_vs_tags_must_fail",
        "r2_l3_bounded_read_and_git_timeout_must_fail",
        "r2_l4_write_lf_atomic_cr_and_mkstemp_must_fail",
        "r2_l5_tampered_closure_summary_and_lakefile_anchor_must_fail",
        "r2_l6_git_dir_swap_toctou_and_url_scheme_must_fail",
    )
    r3_high_ids = (
        "r3_h1_whole_doc_negation_inversion_must_fail",
        "r3_h2_numeric_and_code_word_overlap_bypass_must_fail",
    )
    r3_med_ids = (
        "r3_m1_uncited_report_scope_and_numeric_code_scan_must_fail",
        "r3_m2_conflict_1word_or_topic_and_no_opposition_must_fail",
        "r3_m3_spelled_one_and_ordinals_must_fail",
        "r3_m4_git_env_and_local_config_bypass_must_fail",
        "r3_m5_distinct_low_controls_1to1_enforced",
        "r3_m6_prereg_unbound_tamper_must_fail",
        "r3_m7_subprocess_called_process_error_caught_cleanly",
    )
    r4_high_ids = (
        "r4_h1_contraction_homoglyph_and_newline_negation_must_fail",
    )
    r4_med_ids = (
        "r4_m1_conflict_run_label_no_opposition_must_fail",
        "r4_m2_one_char_code_arg_and_var_binding_must_fail",
        "r4_m3_syriac_thaana_rtl_detection_must_fail",
    )
    r5_high_ids = (
        "r5_h1_primary_doc_and_excerpt_hidden_unicode_must_fail",
        "r5_h2_nfkc_and_small_cap_confusables_must_fail",
    )
    r5_med_ids = (
        "r5_m1_one_char_var_a_numeric_binding_must_fail",
        "r5_m2_multiline_call_arg_binding_must_fail",
        "r5_m3_snake_case_run_label_no_opposition_must_fail",
        "r5_m4_whole_doc_ungrounded_conflict_fallback_must_fail",
        "r5_m5_exotic_apostrophe_and_space_contraction_must_fail",
    )
    r6_high_ids = (
        "r6_h1_combining_cgj_blank_mixed_ascii_must_fail",
    )
    r6_med_ids = (
        "r6_m1_one_char_var_a_symbolic_contexts_must_fail",
        "r6_m2_short_negated_reply_and_nl_split_must_fail",
    )
    r7_high_ids = (
        "r7_h1_strict_ascii_allowlist_pua_unassigned_objrepl_must_fail",
    )
    r7_med_ids = (
        "r7_m1_intervening_filler_and_by_no_means_retraction_must_fail",
        "r7_m2_subscripted_var_a_bracket_indexing_must_fail",
        "r7_m3_lean_strict_ascii_allowlist_hidden_unicode_must_fail",
    )

    kill_gates = {
        "KG-S201-P244A": "PASS" if kg_p244a else "FAIL",
        "KG-S201-BACKFILL-L3": "PASS" if kg_backfill_l3 else "FAIL",
        "KG-S201-DEMOLAB3-RTL": "PASS" if kg_rtl else "FAIL",
        "KG-S201-R5-SUITE": "PASS" if kg_r5_all else "FAIL",
    }
    overall_pass = all(v == "PASS" for v in kill_gates.values()) and upstream["read_only_verified"] and hygiene["clean"]
    exact_q_pass_ratio = Fraction(r5["must_fail_caught"] + r5["positive_passed"], r5["total_controls"])

    payload: dict[str, Any] = {
        "schema": SCHEMA_VERDICT,
        "track_id": prereg["track_id"],
        "exp_id": prereg["exp_id"],
        "cpu_only": True,
        "prereg_sha256": prereg_sha,
        "prereg_binding": prereg_binding,
        "artifact_sha256s": artifact_hashes,
        "hygiene": hygiene,
        "r1_closure_summary": {
            "high_closed": sum(1 for cid in r1_high_ids if by_id[cid]["passed_control"]),
            "high_total": len(r1_high_ids),
            "medium_closed": sum(1 for cid in r1_med_ids if by_id[cid]["passed_control"]),
            "medium_total": len(r1_med_ids),
            "low_closed": sum(1 for cid in r1_low_ids if by_id[cid]["passed_control"]),
            "low_total": len(r1_low_ids),
        },
        "r2_closure_summary": {
            "high_closed": sum(1 for cid in r2_high_ids if by_id[cid]["passed_control"]),
            "high_total": len(r2_high_ids),
            "medium_closed": sum(1 for cid in r2_med_ids if by_id[cid]["passed_control"]),
            "medium_total": len(r2_med_ids),
            "low_closed": sum(1 for cid in r2_low_ids if by_id[cid]["passed_control"]),
            "low_total": len(r2_low_ids),
        },
        "r3_closure_summary": {
            "high_closed": sum(1 for cid in r3_high_ids if by_id[cid]["passed_control"]),
            "high_total": len(r3_high_ids),
            "medium_closed": sum(1 for cid in r3_med_ids if by_id[cid]["passed_control"]),
            "medium_total": len(r3_med_ids),
        },
        "r4_closure_summary": {
            "high_closed": sum(1 for cid in r4_high_ids if by_id[cid]["passed_control"]),
            "high_total": len(r4_high_ids),
            "medium_closed": sum(1 for cid in r4_med_ids if by_id[cid]["passed_control"]),
            "medium_total": len(r4_med_ids),
        },
        "r5_closure_summary": {
            "high_closed": sum(1 for cid in r5_high_ids if by_id[cid]["passed_control"]),
            "high_total": len(r5_high_ids),
            "medium_closed": sum(1 for cid in r5_med_ids if by_id[cid]["passed_control"]),
            "medium_total": len(r5_med_ids),
        },
        "r6_closure_summary": {
            "high_closed": sum(1 for cid in r6_high_ids if by_id[cid]["passed_control"]),
            "high_total": len(r6_high_ids),
            "medium_closed": sum(1 for cid in r6_med_ids if by_id[cid]["passed_control"]),
            "medium_total": len(r6_med_ids),
        },
        "r7_closure_summary": {
            "high_closed": sum(1 for cid in r7_high_ids if by_id[cid]["passed_control"]),
            "high_total": len(r7_high_ids),
            "medium_closed": sum(1 for cid in r7_med_ids if by_id[cid]["passed_control"]),
            "medium_total": len(r7_med_ids),
        },
        "r5_controls": r5,
        "r5_exact_pass_ratio": rd._fmt_q(exact_q_pass_ratio),
        "unittest_summary": ut,
        "research_dag_selftest_sha256": dag_self_test["payload_sha256"],
        "upstream_readonly_inspection": upstream,
        "kill_gates": kill_gates,
        "overall_verdict": "PASS" if overall_pass else "FAIL",
    }
    payload_sha = hashlib.sha256(rd.canonical_json_bytes(payload)).hexdigest()
    return {
        **payload,
        "deterministic_payload_sha256": payload_sha,
    }


def render_stage1_report(verdict: dict[str, Any], verdict_sha256: str) -> str:
    r5 = verdict["r5_controls"]
    ut = verdict["unittest_summary"]
    up = verdict["upstream_readonly_inspection"]
    cl1 = verdict["r1_closure_summary"]
    cl2 = verdict["r2_closure_summary"]
    cl3 = verdict["r3_closure_summary"]
    cl4 = verdict["r4_closure_summary"]
    cl5 = verdict["r5_closure_summary"]
    cl6 = verdict["r6_closure_summary"]
    cl7 = verdict["r7_closure_summary"]
    pb = verdict["prereg_binding"]
    lines: list[str] = [
        "# Track S201 (`EXP-Q102a` + `BACKFILL-L3` Guard Fusion) Stage-1 Report",
        "",
        f"- **Schema:** `{verdict['schema']}`",
        f"- **Overall Verdict:** `{verdict['overall_verdict']}` | **R5 Control Ratio (Q):** `{verdict['r5_exact_pass_ratio']}`",
        f"- **R1 Audit Closures:** `HIGH {cl1['high_closed']}/{cl1['high_total']}`, `MED {cl1['medium_closed']}/{cl1['medium_total']}`, `LOW {cl1['low_closed']}/{cl1['low_total']}`",
        f"- **R2 Audit Closures:** `HIGH {cl2['high_closed']}/{cl2['high_total']}`, `MED {cl2['medium_closed']}/{cl2['medium_total']}`, `LOW {cl2['low_closed']}/{cl2['low_total']}`",
        f"- **R3 Audit Closures:** `HIGH {cl3['high_closed']}/{cl3['high_total']}`, `MED {cl3['medium_closed']}/{cl3['medium_total']}`",
        f"- **R4 Audit Closures:** `HIGH {cl4['high_closed']}/{cl4['high_total']}`, `MED {cl4['medium_closed']}/{cl4['medium_total']}`",
        f"- **R5 Audit Closures:** `HIGH {cl5['high_closed']}/{cl5['high_total']}`, `MED {cl5['medium_closed']}/{cl5['medium_total']}`",
        f"- **R6 Audit Closures:** `HIGH {cl6['high_closed']}/{cl6['high_total']}`, `MED {cl6['medium_closed']}/{cl6['medium_total']}`",
        f"- **R7 Audit Closures:** `HIGH {cl7['high_closed']}/{cl7['high_total']}`, `MED {cl7['medium_closed']}/{cl7['medium_total']}`",
        f"- **PREREG Binding:** `required_r5_controls={pb['required_r5_count']}`, `budget_spec_bound={pb['budget_spec_bound']}`, `mutation_gate_bound={pb['mutation_gate_bound']}`",
        f"- **PREREG SHA-256:** `{verdict['prereg_sha256']}`",
        f"- **STAGE1_VERDICT SHA-256:** `{verdict_sha256}`",
        f"- **Deterministic Payload SHA-256:** `{verdict['deterministic_payload_sha256']}`",
        f"- **Execution Mode:** CPU-only pure Python stdlib (`int` / `Fraction`, `0` GPU/PyTorch/Claude, `0` floats on trust paths)",
        "",
        "## 1. Kill Gates & R5 Adversarial Controls",
        "",
        f"- **Kill Gates:** `KG-S201-P244A={verdict['kill_gates']['KG-S201-P244A']}`, `KG-S201-BACKFILL-L3={verdict['kill_gates']['KG-S201-BACKFILL-L3']}`, `KG-S201-DEMOLAB3-RTL={verdict['kill_gates']['KG-S201-DEMOLAB3-RTL']}`, `KG-S201-R5-SUITE={verdict['kill_gates']['KG-S201-R5-SUITE']}`",
        f"- **R5 Must-Fail Controls Caught:** `{r5['must_fail_caught']}/{r5['must_fail_total']}` | **Positive Controls:** `{r5['positive_passed']}/{r5['positive_total']}` (`0` false positives)",
        f"- **Unit Test Suite (`test_research_dag.py`):** `tests_run={ut['tests_run']}`, `failures={ut['failures']}`, `errors={ut['errors']}`, `skipped={ut['skipped']}`",
        "",
        "| Control ID | Expected | Actual | Gate Reasons | Detail |",
        "|---|---|---|---|---|",
    ]
    for c in r5["controls"]:
        reasons = ", ".join(c["gate_reasons"]) if c["gate_reasons"] else "NONE"
        lines.append(f"| `{c['control_id']}` | `{c['expected_verdict']}` | `{c['actual_verdict']}` | `{reasons}` | {c['detail']} |")

    lines.extend([
        "",
        "## 2. Clean Multi-Branch Research-DAG Coverage Ratios (`Fraction`)",
        "",
    ])
    for k, v in sorted(r5["clean_dag_coverage_ratios"].items()):
        lines.append(f"- `{k}`: `{v}`")

    lines.extend([
        "",
        "## 3. Read-Only Upstream Integration Audit (`aletheia-s168-velocity-engine`)",
        "",
        f"- **Repo (`$HOME/Projects/expedition/{up['repo_rel']}`):** `HEAD={up['head_sha']}`, `dirty_count={up['dirty_count']}`, `read_only_verified={up['read_only_verified']}`",
        "",
        "## 4. Pinned Deliverable SHA-256 Manifest",
        "",
        "| File | SHA-256 |",
        "|---|---|",
    ])
    for name in sorted(verdict["artifact_sha256s"]):
        lines.append(f"| `{name}` | `{verdict['artifact_sha256s'][name]}` |")
    lines.extend([
        "",
        "## 5. Law-4 Scope & Deterministic Boundary Note",
        "",
        "- **Exact Deterministic Security Gates:** DAG acyclicity, track/step/loop budgets, reverse UTF-8 byte-span & SHA-256 excerpt binding, a mathematically closed strict printable-ASCII allowlist (`0x20..0x7E` + `\\n\\r\\t`, rejecting all other codepoints/controls immediately as `NON_ASCII_OR_CONTROL_CHAR`) in `verify_research_dag` (claims, excerpts, `primary_docs`, `report_text`, and metadata) and `verify_proof_harness_integrity` (Lean proof text), a dedicated scoped Unicode RTL script allowlist (`check_rtl_bidi_safety`, preserving printable ASCII/whitespace + Arabic/Hebrew/Syriac/Thaana/N'Ko/Adlam letters/digits/marks solely inside `rtl_artifacts` while rejecting `Cf`/`Cc`/`Cs`/`Co`/`Cn`/`U+FFFC`/`U+2800` and non-RTL scripts), Lean 4 comment/string lexing, and `O_NOFOLLOW`/git pin integrity checks are exact deterministic security checks.",
        "- **Lexical Sanity Guard Scope:** English polarity, contraction expansion, multi-sentence retraction checks, spelled-number matching, and 2/3 prose-word overlap heuristics are defense-in-depth lexical sanity guards, not an adversarial NLI or general semantic prover.",
        "",
    ])
    return "\n".join(lines)


def _load_and_verify_prereg() -> tuple[dict[str, Any], str]:
    p_path = TRACK_DIR / PREREG_FILENAME
    raw = _read_regular_nofollow(p_path)
    sha = hashlib.sha256(raw).hexdigest()
    _require(hmac.compare_digest(sha, PINNED_PREREG_SHA256), "PREREG_SHA_MISMATCH", f"{sha} != {PINNED_PREREG_SHA256}")
    parsed = rd.parse_strict_json_bytes(raw, PREREG_FILENAME)
    return parsed, sha


def run_write_stage1() -> int:
    prereg, prereg_sha = _load_and_verify_prereg()
    artifact_hashes = _collect_artifact_hashes()
    verdict = evaluate_s201_verdict(prereg, prereg_sha, artifact_hashes)
    verdict_bytes = (json.dumps(verdict, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode("utf-8")
    verdict_sha = _write_lf_atomic(TRACK_DIR / VERDICT_FILENAME, verdict_bytes)
    report_text = render_stage1_report(verdict, verdict_sha)
    report_sha = _write_lf_atomic(TRACK_DIR / REPORT_FILENAME, report_text.encode("utf-8"))
    out = {
        "schema": "aletheia.s201.write_done.v1",
        "overall_verdict": verdict["overall_verdict"],
        "verdict_sha256": verdict_sha,
        "report_sha256": report_sha,
        "deterministic_payload_sha256": verdict["deterministic_payload_sha256"],
        "r5_must_fail_caught": verdict["r5_controls"]["must_fail_caught"],
        "r5_must_fail_total": verdict["r5_controls"]["must_fail_total"],
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=True))
    return 0 if verdict["overall_verdict"] == "PASS" else 1


def run_check_verdict(verdict_path: Path) -> int:
    prereg, prereg_sha = _load_and_verify_prereg()
    raw_verdict = _read_regular_nofollow(verdict_path)
    verdict = rd.parse_strict_json_bytes(raw_verdict, verdict_path.name)
    actual_verdict_sha = hashlib.sha256(raw_verdict).hexdigest()

    artifact_hashes = _collect_artifact_hashes()
    _require(_strict_json_equal(artifact_hashes, verdict.get("artifact_sha256s")), "ARTIFACT_SHA_MISMATCH", "pinned deliverable hash mismatch")
    rederived = evaluate_s201_verdict(prereg, prereg_sha, artifact_hashes)
    _require(_strict_json_equal(rederived, verdict), "REDERIVED_MISMATCH", "rederived verdict != STAGE1_VERDICT.json")

    rep_bytes = _read_regular_nofollow(TRACK_DIR / REPORT_FILENAME)
    actual_report = rep_bytes.decode("utf-8")
    expected_report = render_stage1_report(rederived, actual_verdict_sha)
    _require(actual_report == expected_report, "REPORT_MISMATCH", "STAGE1_REPORT.md != rendered report")

    out = {
        "schema": "aletheia.s201.check.v1",
        "overall_verdict": verdict["overall_verdict"],
        "rederived_eq_verdict": True,
        "report_eq_rendered": True,
        "r5_must_fail_caught": verdict["r5_controls"]["must_fail_caught"],
        "r5_must_fail_total": verdict["r5_controls"]["must_fail_total"],
        "r5_positive_passed": verdict["r5_controls"]["positive_passed"],
        "r5_positive_total": verdict["r5_controls"]["positive_total"],
        "unittest_tests_run": verdict["unittest_summary"]["tests_run"],
        "prereg_sha256": prereg_sha,
        "verdict_sha256": actual_verdict_sha,
        "report_sha256": hashlib.sha256(rep_bytes).hexdigest(),
        "deterministic_payload_sha256": verdict["deterministic_payload_sha256"],
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=True))
    return 0 if verdict["overall_verdict"] == "PASS" else 1


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S201 Deterministic Runner & --check")
    mode = parser.add_mutually_exclusive_group(required=False)
    mode.add_argument("--write-stage1", action="store_true", help="Run full verification and write STAGE1_VERDICT.json + STAGE1_REPORT.md")
    mode.add_argument("--check", type=Path, default=None, help="Fail-closed verification of STAGE1_VERDICT.json & STAGE1_REPORT.md")
    args = parser.parse_args(list(argv) if argv is not None else None)

    try:
        if args.write_stage1:
            return run_write_stage1()
        target = args.check if args.check is not None else (TRACK_DIR / VERDICT_FILENAME)
        return run_check_verdict(target)
    except (S201CheckError, rd.ResearchDagError, OSError, subprocess.SubprocessError, UnicodeError, ValueError) as exc:
        sys.stderr.write(f"FAIL: {exc}\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
