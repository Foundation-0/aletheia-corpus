"""Independent clean-room pre-push check for #652 Repo-Sync PRs:
  1. Foundation-0/math0 @ d616b04027a29d1b452fcf5972205223065b28b2
     (feat/stream-alpoge-deligne-and-generalised-si)
  2. Moissanite-Labs/siliquant @ 5b680534e134d00f99e50eaa16dbe1aca7dac933
     (feat/stream-sparse-weighing-rotations-audit101r2)
  3. Staged PR bodies & siliquant#25 comment under symbiosis/stream/collab-sync/

Pure Python 3 stdlib only. Zero floats. Zero bare asserts. Strictly read-only.
"""

import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys

MATH0_REPO = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0-stream1")
SILIQUANT_REPO = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliquant-stream1")
COLLAB_SYNC = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/stream/collab-sync")
STREAM_S2 = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/stream/track-s2-alpoge-deligne")
STREAM_S5 = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/stream/track-s5-generalised-si")

EXPECTED_MATH0_HEAD = "d616b04027a29d1b452fcf5972205223065b28b2"
EXPECTED_MATH0_BRANCH = "feat/stream-alpoge-deligne-and-generalised-si"
EXPECTED_SILIQUANT_HEAD = "5b680534e134d00f99e50eaa16dbe1aca7dac933"
EXPECTED_SILIQUANT_BRANCH = "feat/stream-sparse-weighing-rotations-audit101r2"

EXPECTED_DRAFT_SHAS = {
    "PR_MATH0_STREAM1_BODY.md": "973c32304d169492b8c1cbbba28fe929de7e7fc3fced74b71cc011dae4560325",
    "PR_SILIQUANT_WEIGHING_BODY.md": "2d6d614394a98b1d49d4942dafa291f4acead1a12ce8010df8021590fda8db36",
    "COMMENT_SILIQUANT_ISSUE25.md": "87dc54251141f42f5d09fb33a69dfd1d71936b5d758b5e01f7a9024b44aa6b90",
}

EXPECTED_AD_CERT_SHA = "b2c0ba0b662024c2d74256b9fc3c935701eca6b6d0862a23d1105ccd35924bf4"
EXPECTED_GSI_STANDALONE_SHA = "59511dde9f141b0dbd8c0060f6c4c03c9f7faddce500498ce5430e5d21643213"

LEAK_RE = re.compile(r"/home/|file:///|/Users/")
LINK_RE = re.compile(r"\[[^\]]*\]\(([^)]+)\)")


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_out(repo: pathlib.Path, *args: str) -> str:
    return subprocess.check_output(
        ["git", "-C", str(repo), *args],
        text=True,
    ).strip()


def run_isolated(script: pathlib.Path, extra_args: list[str]) -> tuple[int, str]:
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        [sys.executable, "-I", "-B", "-W", "error", str(script), *extra_args],
        cwd="/tmp",
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.returncode, hashlib.sha256(proc.stdout.encode("utf-8")).hexdigest()


def check_links_and_leaks(paths: list[pathlib.Path]) -> tuple[int, int, int]:
    total_links = 0
    broken_links = 0
    leak_hits = 0
    for p in paths:
        txt = p.read_text(encoding="utf-8")
        if LEAK_RE.search(txt):
            leak_hits += 1
        if p.suffix == ".md":
            for m in LINK_RE.finditer(txt):
                tgt = m.group(1).strip()
                if tgt.startswith(("http://", "https://", "mailto:", "#")):
                    continue
                total_links += 1
                resolved = (p.parent / tgt.split("#")[0]).resolve()
                if not resolved.exists():
                    broken_links += 1
    return total_links, broken_links, leak_hits


def main() -> int:
    checks: dict[str, bool] = {}

    # 1. math0-stream1 git state & diff purity
    m0_head = git_out(MATH0_REPO, "rev-parse", "HEAD")
    m0_branch = git_out(MATH0_REPO, "rev-parse", "--abbrev-ref", "HEAD")
    m0_ab = git_out(MATH0_REPO, "rev-list", "--left-right", "--count", "origin/main...HEAD")
    m0_dirty = git_out(MATH0_REPO, "status", "--porcelain")
    m0_diff_lines = git_out(MATH0_REPO, "diff", "--name-status", "origin/main...HEAD").splitlines()
    m0_added_only = (
        len(m0_diff_lines) == 11
        and all(
            ln.startswith("A\tstudies/stream-alpoge-deligne-audit098r/")
            or ln.startswith("A\tstudies/stream-generalised-si-audit101r2/")
            for ln in m0_diff_lines
        )
    )
    checks["math0_head_branch_ahead_clean"] = (
        m0_head == EXPECTED_MATH0_HEAD
        and m0_branch == EXPECTED_MATH0_BRANCH
        and m0_ab == "0\t1"
        and m0_dirty == ""
    )
    checks["math0_add_only_11_study_files"] = m0_added_only
    checks["math0_pycache_zero"] = not any(MATH0_REPO.rglob("__pycache__"))

    # 2. siliquant-stream1 git state & diff purity
    sq_head = git_out(SILIQUANT_REPO, "rev-parse", "HEAD")
    sq_branch = git_out(SILIQUANT_REPO, "rev-parse", "--abbrev-ref", "HEAD")
    sq_ab = git_out(SILIQUANT_REPO, "rev-list", "--left-right", "--count", "origin/main...HEAD")
    sq_dirty = git_out(SILIQUANT_REPO, "status", "--porcelain")
    sq_diff_lines = git_out(SILIQUANT_REPO, "diff", "--name-status", "origin/main...HEAD").splitlines()
    sq_added_only = (
        len(sq_diff_lines) == 6
        and all(
            ln.startswith("A\tstudies/expedition-generalised-si-weighing-rotations/")
            for ln in sq_diff_lines
        )
    )
    checks["siliquant_head_branch_ahead_clean"] = (
        sq_head == EXPECTED_SILIQUANT_HEAD
        and sq_branch == EXPECTED_SILIQUANT_BRANCH
        and sq_ab == "0\t1"
        and sq_dirty == ""
    )
    checks["siliquant_add_only_6_study_files"] = sq_added_only
    checks["siliquant_pycache_zero"] = not any(SILIQUANT_REPO.rglob("__pycache__"))

    # 3. Byte-identical parity with independently verified stream receipts
    m0_s2 = MATH0_REPO / "studies" / "stream-alpoge-deligne-audit098r"
    m0_s5 = MATH0_REPO / "studies" / "stream-generalised-si-audit101r2"
    sq_s5 = SILIQUANT_REPO / "studies" / "expedition-generalised-si-weighing-rotations"

    s2_files = [
        "alpoge_deligne_certifier.py",
        "test_alpoge_deligne_r5.py",
        "alpoge_deligne_certificate.json",
        "AUDIT_098_ALPOGE_DELIGNE_REPORT.md",
    ]
    s5_files = [
        "generalised_si_certifier.py",
        "test_generalised_si_r5.py",
        "generalised_si_certificate.json",
        "generalised_si_catalog.json",
        "GENERALISED_SI_CATALOG.md",
    ]
    checks["math0_s2_byte_identical_to_audit098r"] = all(
        sha256_file(STREAM_S2 / f) == sha256_file(m0_s2 / f) for f in s2_files
    )
    checks["math0_s5_byte_identical_to_audit101r2"] = all(
        sha256_file(STREAM_S5 / f) == sha256_file(m0_s5 / f) for f in s5_files
    )
    checks["siliquant_s5_byte_identical_to_audit101r2"] = all(
        sha256_file(STREAM_S5 / f) == sha256_file(sq_s5 / f) for f in s5_files
    )

    # 4. Isolated -I replay inside both repo checkouts
    rc_ad, sha_ad = run_isolated(m0_s2 / "alpoge_deligne_certifier.py", ["--json"])
    rc_m5, sha_m5 = run_isolated(m0_s5 / "generalised_si_certifier.py", ["--standalone", "--json"])
    rc_s5, sha_s5 = run_isolated(sq_s5 / "generalised_si_certifier.py", ["--standalone", "--json"])
    checks["math0_ad_isolated_matches_disk"] = (
        rc_ad == 0
        and sha_ad == EXPECTED_AD_CERT_SHA
        and sha_ad == sha256_file(m0_s2 / "alpoge_deligne_certificate.json")
    )
    checks["math0_gsi_standalone_isolated_match"] = rc_m5 == 0 and sha_m5 == EXPECTED_GSI_STANDALONE_SHA
    checks["siliquant_gsi_standalone_isolated_match"] = rc_s5 == 0 and sha_s5 == EXPECTED_GSI_STANDALONE_SHA

    rc_t1, _ = run_isolated(m0_s2 / "test_alpoge_deligne_r5.py", [])
    rc_t2, _ = run_isolated(m0_s5 / "test_generalised_si_r5.py", [])
    rc_t3, _ = run_isolated(sq_s5 / "test_generalised_si_r5.py", [])
    checks["all_repo_unit_tests_pass_isolated"] = rc_t1 == 0 and rc_t2 == 0 and rc_t3 == 0

    # 5. Staged draft SHAs, zero leaks, zero broken MD links
    draft_paths = [COLLAB_SYNC / name for name in EXPECTED_DRAFT_SHAS]
    checks["staged_draft_shas_match"] = all(
        sha256_file(COLLAB_SYNC / name) == exp for name, exp in EXPECTED_DRAFT_SHAS.items()
    )

    all_checked_files = (
        sorted(m0_s2.glob("*"))
        + sorted(m0_s5.glob("*"))
        + sorted(sq_s5.glob("*"))
        + draft_paths
    )
    total_links, broken_links, leak_hits = check_links_and_leaks(all_checked_files)
    checks["zero_local_path_leaks"] = leak_hits == 0
    checks["zero_broken_markdown_links"] = broken_links == 0 and total_links >= 20

    # 6. Final pycache check after isolated executions
    checks["final_pycache_zero_both_repos"] = (
        not any(MATH0_REPO.rglob("__pycache__"))
        and not any(SILIQUANT_REPO.rglob("__pycache__"))
    )

    overall = all(checks.values())
    out = {
        "check_id": "check_097_repo_sync_math0_siliquant",
        "audit_id": "AUDIT-SYNC-MATH0-SILIQUANT",
        "math0_head": m0_head,
        "siliquant_head": sq_head,
        "total_links_checked": total_links,
        "broken_links": broken_links,
        "leak_hits": leak_hits,
        "checks": checks,
        "passed_count": sum(1 for v in checks.values() if v),
        "total_checks": len(checks),
        "overall_clean": overall,
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":")) + "\n")
    return 0 if overall else 1


if __name__ == "__main__":
    raise SystemExit(main())
