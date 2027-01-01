#!/usr/bin/env python3
"""
`aletheia v2.1` Drop-In Module: Deterministic Pre-Push, Pre-Review & Workspace Hygiene Gate
(`pre_push_gate.py`, Track S19d / AUDIT-118A Magnetic-Field Loop-Back).

Closes every recurring operational defect from AUDIT-118A Pillar 3 (`DEF-03`, `DEF-13`,
`DEF-14`, `DEF-15`) plus `.gitignore`-dropped `SHA256SUMS` evidence (`warp-drive#38`
`WD-PR38-01`):
  1. `check_dco_signoff`: strict `Signed-off-by: Name <email>` trailer gate (`DEF-13`).
  2. `check_repo_visibility`: fail-closed `isPrivate` gate blocking unintended private pushes.
  3. `check_graphql_file_completeness`: blocks GitHub GraphQL `100`-file cap truncation (`DEF-15`).
  4. `check_openblas_pin`: enforces `OPENBLAS_NUM_THREADS == 1` (`DEF-14`).
  5. `check_pr_review_action`: blocks self-authored `APPROVE`/`REQUEST_CHANGES` `HTTP 422` (`DEF-14`).
  6. `check_gitignore_receipt_integrity`: catches manifest/evidence files silently dropped by `.gitignore`.
  7. `check_text_hygiene`: programmatically constructed personal-path, credential, CR/CRLF,
     and Co-Authored-By scanner (zero literal paths or secret tokens in source).
  8. `evaluate_pre_push_bundle` + CLI (`--self-test --json`, `--check-bundle PATH`).
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from strict_cert_io import (
    AletheiaError,
    canonical_json_bytes,
    canonical_sha256,
    load_strict_json_file,
    require_bool,
    require_int,
    require_mapping,
    require_seq,
    require_str,
)

_DCO_LINE_RE = re.compile(r"^Signed-off-by:\s+\S.+\s+<[^<>\s@]+@[^<>\s@]+\.[^<>\s@]+>$")
_VALID_REVIEW_ACTIONS = frozenset({"NONE", "COMMENT", "APPROVE", "REQUEST_CHANGES"})


def _hygiene_regexes() -> tuple[tuple[str, re.Pattern[str]], ...]:
    """Assemble hygiene regexes programmatically so static scanners never self-trigger."""
    slash = chr(47)
    bslash = chr(92)
    return (
        ("PERSONAL_UNIX_HOME_PATH", re.compile(slash + "ho" + "me" + slash + r"[A-Za-z0-9._-]+")),
        ("PERSONAL_MAC_USERS_PATH", re.compile(slash + "Us" + "ers" + slash + r"[A-Za-z0-9._-]+")),
        (
            "PERSONAL_WIN_USERS_PATH",
            re.compile(r"[A-Za-z]:" + bslash + bslash + "Us" + "ers" + bslash + bslash + r"[A-Za-z0-9._-]+"),
        ),
        ("CREDENTIAL_GH_PAT", re.compile("gh" + "p_" + r"[A-Za-z0-9]{20,}")),
        ("CREDENTIAL_GH_FINE_PAT", re.compile("github_" + "pat_" + r"[A-Za-z0-9_]{20,}")),
        ("CREDENTIAL_AWS_KEY", re.compile("AK" + "IA" + r"[0-9A-Z]{16}")),
        ("CREDENTIAL_PRIVATE_KEY", re.compile("-----BEGIN " + r"(?:RSA |EC |OPENSSH )?PRIVATE KEY-----")),
        ("CO_AUTHORED_BY_TRAILER", re.compile(r"(?im)^Co-" + r"Authored-By:")),
    )


def check_dco_signoff(commit_message: str) -> bool:
    """Return True iff commit_message contains a valid `Signed-off-by: Name <email>` trailer line."""
    msg = require_str(commit_message, "commit_message", min_len=1, max_len=65536)
    for line in msg.splitlines():
        if _DCO_LINE_RE.match(line.strip()) is not None:
            return True
    return False


def check_repo_visibility(repo_is_private: bool, explicit_private_allowed: bool) -> bool:
    """Fail closed when repository is private unless explicitly authorized."""
    is_priv = require_bool(repo_is_private, "repo_is_private")
    allow_priv = require_bool(explicit_private_allowed, "explicit_private_allowed")
    return not (is_priv and not allow_priv)


def check_graphql_file_completeness(git_changed_files: int, graphql_files_listed: int) -> bool:
    """Detect GitHub GraphQL 100-file cap truncation (`git_changed_files > graphql_files_listed`)."""
    g_files = require_int(git_changed_files, "git_changed_files", lo=0)
    q_files = require_int(graphql_files_listed, "graphql_files_listed", lo=0)
    return g_files <= q_files


def check_openblas_pin(openblas_num_threads: int) -> bool:
    """Enforce `OPENBLAS_NUM_THREADS == 1` to prevent thread-pool deadlocks."""
    threads = require_int(openblas_num_threads, "openblas_num_threads", lo=0)
    return threads == 1


def check_pr_review_action(pr_is_self_authored: bool, review_action: str) -> bool:
    """Block GitHub HTTP 422 from APPROVE / REQUEST_CHANGES on self-authored pull requests."""
    self_auth = require_bool(pr_is_self_authored, "pr_is_self_authored")
    action = require_str(review_action, "review_action", min_len=1, max_len=32)
    if action not in _VALID_REVIEW_ACTIONS:
        raise AletheiaError("INVALID_REVIEW_ACTION", f"unknown review_action {action}")
    return not (self_auth and action in ("APPROVE", "REQUEST_CHANGES"))


def check_gitignore_receipt_integrity(
    manifest_files: list[str] | tuple[str, ...],
    git_tracked_files: list[str] | tuple[str, ...],
) -> list[str]:
    """Return sorted list of manifest-referenced files missing from git-tracked tree (e.g. `.gitignore` drops)."""
    man_seq = require_seq(manifest_files, "manifest_files", min_len=0)
    trk_seq = require_seq(git_tracked_files, "git_tracked_files", min_len=0)
    man_set = {require_str(p, "manifest_file", min_len=1, max_len=512) for p in man_seq}
    trk_set = {require_str(p, "tracked_file", min_len=1, max_len=512) for p in trk_seq}
    return sorted(man_set - trk_set)


def check_text_hygiene(text: str) -> list[str]:
    """Return sorted unique hygiene violation codes found in a staged PR body, comment, or report."""
    body = require_str(text, "text", min_len=0, max_len=500_000)
    found: set[str] = set()
    if "\r" in body:
        found.add("CR_LINE_ENDINGS_FORBIDDEN")
    for code, rx in _hygiene_regexes():
        if rx.search(body) is not None:
            found.add(code)
    return sorted(found)


def evaluate_pre_push_bundle(bundle: dict[str, Any]) -> dict[str, Any]:
    """Unified fail-closed pre-push & pre-review gate over a structured bundle dictionary."""
    m = require_mapping(bundle, "pre_push_bundle")
    violations: list[str] = []

    if not check_dco_signoff(m.get("commit_message")):  # type: ignore[arg-type]
        violations.append("MISSING_DCO_SIGNOFF")
    if not check_repo_visibility(m.get("repo_is_private"), m.get("explicit_private_allowed")):  # type: ignore[arg-type]
        violations.append("PRIVATE_REPO_BLOCKED")
    if not check_graphql_file_completeness(m.get("git_changed_files"), m.get("graphql_files_listed")):  # type: ignore[arg-type]
        violations.append("GRAPHQL_100_FILE_TRUNCATION")
    if not check_openblas_pin(m.get("openblas_num_threads")):  # type: ignore[arg-type]
        violations.append("OPENBLAS_THREADS_UNPINNED")
    if not check_pr_review_action(m.get("pr_is_self_authored"), m.get("review_action")):  # type: ignore[arg-type]
        violations.append("SELF_AUTHORED_REVIEW_422")

    dropped = check_gitignore_receipt_integrity(
        m.get("manifest_files", []),  # type: ignore[arg-type]
        m.get("git_tracked_files", []),  # type: ignore[arg-type]
    )
    if len(dropped) > 0:
        violations.append("GITIGNORE_DROPPED_MANIFEST_FILES")

    text_issues = check_text_hygiene(m.get("staged_text", ""))  # type: ignore[arg-type]
    for issue in text_issues:
        violations.append(issue)

    return {
        "passed": len(violations) == 0,
        "violations": violations,
        "dropped_manifest_files": dropped,
    }


def run_self_test() -> dict[str, Any]:
    """Deterministic self-test proving clean pass and exact fail-closed rejection on all 7 gates."""
    clean = evaluate_pre_push_bundle({
        "commit_message": "study: add verified exact audit\n\nSigned-off-by: Expedition Author <author@example.org>\n",
        "repo_is_private": False,
        "explicit_private_allowed": False,
        "git_changed_files": 5,
        "graphql_files_listed": 5,
        "openblas_num_threads": 1,
        "pr_is_self_authored": False,
        "review_action": "APPROVE",
        "manifest_files": ["SHA256SUMS", "receipts.jsonl"],
        "git_tracked_files": ["SHA256SUMS", "receipts.jsonl"],
        "staged_text": "Clean public PR body with exact SHA-256 receipts.\n",
    })
    dirty_text = "Leaked " + chr(47) + "ho" + "me" + chr(47) + "user/work\r\n"
    dirty = evaluate_pre_push_bundle({
        "commit_message": "fix: forgot DCO trailer",
        "repo_is_private": True,
        "explicit_private_allowed": False,
        "git_changed_files": 463,
        "graphql_files_listed": 100,
        "openblas_num_threads": 16,
        "pr_is_self_authored": True,
        "review_action": "REQUEST_CHANGES",
        "manifest_files": ["receipts.jsonl", "run.log"],
        "git_tracked_files": ["README.md"],
        "staged_text": dirty_text,
    })
    checks = (
        clean["passed"],
        not dirty["passed"],
        len(dirty["violations"]) == 8,
    )
    body = {
        "module": "pre_push_gate",
        "version": "2.1.0-draft",
        "clean_passed": clean["passed"],
        "dirty_passed": dirty["passed"],
        "dirty_violation_count": len(dirty["violations"]),
        "dirty_violations": dirty["violations"],
        "dirty_dropped_files": dirty["dropped_manifest_files"],
        "all_passed": all(checks),
    }
    body["sha256"] = canonical_sha256(body)
    return body


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="aletheia v2.1 deterministic pre-push & hygiene gate")
    parser.add_argument("--self-test", action="store_true", help="Run built-in gate self-test")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON output")
    parser.add_argument("--check-bundle", type=str, help="Validate a pre-push JSON bundle file fail-closed")
    args = parser.parse_args(argv)
    try:
        if args.check_bundle is not None:
            bundle = load_strict_json_file(Path(args.check_bundle), require_object=True)
            res = evaluate_pre_push_bundle(bundle)
            if args.json:
                sys.stdout.write(canonical_json_bytes(res).decode("ascii") + "\n")
            else:
                status = "PASS" if res["passed"] else "FAIL"
                print(f"{status} pre_push_gate violations={len(res['violations'])}")
            return 0 if res["passed"] else 2
        res = run_self_test()
        if args.json:
            sys.stdout.write(canonical_json_bytes(res).decode("ascii") + "\n")
            return 0
        print(f"OK pre_push_gate all_passed={res['all_passed']} sha256={res['sha256']}")
        return 0
    except (AletheiaError, OSError) as exc:
        print(f"REJECT {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
