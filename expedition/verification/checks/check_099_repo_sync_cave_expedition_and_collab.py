"""Independent clean-room pre-push verification for #660:
  1. Foundation-0/cave-expedition (PR #1 branch expedition/sync-audit-020r-and-pr-links
     @ 8dfe2d82fa048b7457693c665c2bcc04f476cc6c)
  2. Staged cross-org collaboration comments under symbiosis/stream/collab-sync/:
     - COMMENT_SILICONCORDAT_GH5.md
     - COMMENT_ALETHEIA_PR1.md
     - COMMENT_MCPROOF_PR16.md

Pure Python 3 stdlib only. Zero floats. Zero bare asserts. Strictly read-only.
"""

import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys

CE_REPO = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/cave-expedition")
COLLAB_SYNC = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/stream/collab-sync")
STREAM_ROOT = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/stream")

EXPECTED_HEAD = "8dfe2d82fa048b7457693c665c2bcc04f476cc6c"
EXPECTED_BRANCH = "expedition/sync-audit-020r-and-pr-links"
EXPECTED_HUB_SHA = "5a636f5c37961e49316a977923d751fce57235aa04ec6a668f787a80d2b645f5"
EXPECTED_COMMENT_SHAS = {
    "COMMENT_SILICONCORDAT_GH5.md": "be7748980735bee7d9b250e7d891391e5ad102733b2cc08cf995d010f73b335d",
    "COMMENT_ALETHEIA_PR1.md": "1def7c96ffcd9b1f25aaf33c076e99e903c1d07793a01c29a6439c780341e19d",
    "COMMENT_MCPROOF_PR16.md": "f64db18e88d71bb296b013ca409de374cdedc5f9637a1ef6eacf9d92577e7763",
}

EXPECTED_S2_CERT_SHA = "b2c0ba0b662024c2d74256b9fc3c935701eca6b6d0862a23d1105ccd35924bf4"
EXPECTED_S3_STANDALONE_SHA = "11aeb6ff6283423050d86edc4d4ad152239d992163b2a3c27d6569f97435ca88"
EXPECTED_S5_STANDALONE_SHA = "59511dde9f141b0dbd8c0060f6c4c03c9f7faddce500498ce5430e5d21643213"

STREAM_PARITY_FILES = (
    "track-s2-alpoge-deligne/alpoge_deligne_certifier.py",
    "track-s2-alpoge-deligne/test_alpoge_deligne_r5.py",
    "track-s2-alpoge-deligne/alpoge_deligne_certificate.json",
    "track-s2-alpoge-deligne/AUDIT_098_ALPOGE_DELIGNE_REPORT.md",
    "track-s3-pattern-sim-grammar/pattern_sim_grammar_oracle.py",
    "track-s3-pattern-sim-grammar/pattern_sim_grammar_audit.py",
    "track-s3-pattern-sim-grammar/test_pattern_sim_grammar_r5.py",
    "track-s3-pattern-sim-grammar/pattern_sim_grammar_certificate.json",
    "track-s3-pattern-sim-grammar/PATTERN_SIM_GRAMMAR_REPORT.md",
    "track-s5-generalised-si/generalised_si_certifier.py",
    "track-s5-generalised-si/test_generalised_si_r5.py",
    "track-s5-generalised-si/generalised_si_certificate.json",
    "track-s5-generalised-si/generalised_si_catalog.json",
    "track-s5-generalised-si/GENERALISED_SI_CATALOG.md",
)

LEAK_RE = re.compile(r"[REDACTED_SECRET:unix_home_path]|file:///|/Users/")
LINK_RE = re.compile(r"\[[^\]]*\]\(([^)]+)\)")


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_out(repo: pathlib.Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def has_float(obj: object) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(has_float(k) or has_float(v) for k, v in obj.items())
    if isinstance(obj, list):
        return any(has_float(v) for v in obj)
    return False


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


def main() -> int:
    checks: dict[str, bool] = {}

    # 1. Git state, branch, ahead count, zero GHA diff, dirty=0, pycache=0
    head = git_out(CE_REPO, "rev-parse", "HEAD")
    branch = git_out(CE_REPO, "rev-parse", "--abbrev-ref", "HEAD")
    ab = git_out(CE_REPO, "rev-list", "--left-right", "--count", "origin/expedition/sync-audit-020r-and-pr-links...HEAD")
    dirty = git_out(CE_REPO, "status", "--porcelain")
    diff_files = git_out(CE_REPO, "diff", "--name-status", "origin/expedition/sync-audit-020r-and-pr-links...HEAD").splitlines()
    gha_diff = git_out(CE_REPO, "diff", "--name-only", "origin/expedition/sync-audit-020r-and-pr-links...HEAD", "--", ".github/workflows")
    checks["git_head_branch_ahead_clean"] = (
        head == EXPECTED_HEAD
        and branch == EXPECTED_BRANCH
        and ab == "0\t1"
        and dirty == ""
        and len(diff_files) == 19
        and gha_diff == ""
    )

    # 2. Pinned SHAs for TEAM_COLLABORATION_HUB.md + 3 staged comments
    checks["hub_sha256_match"] = sha256_file(CE_REPO / "TEAM_COLLABORATION_HUB.md") == EXPECTED_HUB_SHA
    checks["comment_shas_match"] = all(
        sha256_file(COLLAB_SYNC / name) == exp for name, exp in EXPECTED_COMMENT_SHAS.items()
    )

    # 3. Byte-identical parity of all 14 newly committed Wave-1 stream files
    checks["stream_14_files_byte_identical"] = all(
        sha256_file(STREAM_ROOT / rel) == sha256_file(CE_REPO / "symbiosis" / "stream" / rel)
        for rel in STREAM_PARITY_FILES
    )

    # 4. Zero /home/ leaks in git diff and staged comments
    diff_txt = subprocess.check_output(
        ["git", "-C", str(CE_REPO), "diff", "origin/expedition/sync-audit-020r-and-pr-links...HEAD"],
        text=True,
    )
    diff_added_leaks = sum(
        1 for ln in diff_txt.splitlines()
        if ln.startswith("+") and not ln.startswith("+++") and LEAK_RE.search(ln)
    )
    comment_leaks = sum(
        1 for name in EXPECTED_COMMENT_SHAS
        if LEAK_RE.search((COLLAB_SYNC / name).read_text(encoding="utf-8"))
    )
    checks["zero_diff_and_comment_leaks"] = diff_added_leaks == 0 and comment_leaks == 0

    # 5. cross_pollination_graph.json integrity (78 nodes, 122 edges, 0 dangling, 0 floats)
    graph = json.loads((CE_REPO / "cartography" / "symbiosis" / "cross_pollination_graph.json").read_text(encoding="utf-8"))
    nids = [n["id"] for n in graph["nodes"]]
    nset = set(nids)
    dangling = [e for e in graph["edges"] if e["source"] not in nset or e["target"] not in nset]
    checks["cross_pollination_graph_valid"] = (
        len(nids) == 78
        and len(nset) == 78
        and len(graph["edges"]) == 122
        and len(dangling) == 0
        and not has_float(graph)
    )

    # 6. All local markdown links across the repo (excluding pre-existing .agents plugin copies & inline code) valid
    code_span_re = re.compile(r"`[^`]*`")
    total_links = 0
    broken_links = 0
    for md in sorted(CE_REPO.rglob("*.md")):
        if ".git" in md.parts or ".agents" in md.parts:
            continue
        txt = code_span_re.sub("", md.read_text(encoding="utf-8"))
        for m in LINK_RE.finditer(txt):
            tgt = m.group(1).strip()
            if tgt.startswith(("http://", "https://", "mailto:", "#", '"', "'")):
                continue
            total_links += 1
            resolved = (md.parent / tgt.split("#")[0]).resolve()
            if not resolved.exists():
                broken_links += 1
    checks["all_local_md_links_valid"] = broken_links == 0 and total_links >= 105

    # 7. Isolated -I execution of verify_round10_standalone + 3 in-tree stream tracks & R5 suites
    rc_r10, _ = run_isolated(CE_REPO / "verification" / "checks" / "verify_round10_standalone.py", [])
    rc_s2, sha_s2 = run_isolated(CE_REPO / "symbiosis" / "stream" / "track-s2-alpoge-deligne" / "alpoge_deligne_certifier.py", ["--json"])
    rc_s3, sha_s3 = run_isolated(CE_REPO / "symbiosis" / "stream" / "track-s3-pattern-sim-grammar" / "pattern_sim_grammar_audit.py", ["--standalone", "--json"])
    rc_s5, sha_s5 = run_isolated(CE_REPO / "symbiosis" / "stream" / "track-s5-generalised-si" / "generalised_si_certifier.py", ["--standalone", "--json"])
    checks["isolated_r10_and_stream_replays"] = (
        rc_r10 == 0
        and rc_s2 == 0 and sha_s2 == EXPECTED_S2_CERT_SHA
        and rc_s3 == 0 and sha_s3 == EXPECTED_S3_STANDALONE_SHA
        and rc_s5 == 0 and sha_s5 == EXPECTED_S5_STANDALONE_SHA
    )

    rc_t2, _ = run_isolated(CE_REPO / "symbiosis" / "stream" / "track-s2-alpoge-deligne" / "test_alpoge_deligne_r5.py", [])
    rc_t3, _ = run_isolated(CE_REPO / "symbiosis" / "stream" / "track-s3-pattern-sim-grammar" / "test_pattern_sim_grammar_r5.py", [])
    rc_t5, _ = run_isolated(CE_REPO / "symbiosis" / "stream" / "track-s5-generalised-si" / "test_generalised_si_r5.py", [])
    checks["all_stream_unit_tests_pass_isolated"] = rc_t2 == 0 and rc_t3 == 0 and rc_t5 == 0

    checks["final_pycache_zero"] = not any(CE_REPO.rglob("__pycache__"))

    overall = all(checks.values())
    out = {
        "check_id": "check_099_repo_sync_cave_expedition_and_collab",
        "audit_id": "AUDIT-SYNC-CAVE-COLLAB",
        "head": head,
        "total_links_checked": total_links,
        "broken_links": broken_links,
        "checks": checks,
        "passed_count": sum(1 for v in checks.values() if v),
        "total_checks": len(checks),
        "overall_clean": overall,
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":")) + "\n")
    return 0 if overall else 1


if __name__ == "__main__":
    raise SystemExit(main())
