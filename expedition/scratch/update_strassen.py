#!/usr/bin/env python3
"""Promote strassen-spectrum-dsi from PR-head-pending to its merged main SHA,
then regenerate the whole ground0 tree from the single source of truth."""
import json, subprocess, sys
from pathlib import Path

WORK = Path("[REDACTED_SECRET:unix_home_path]/.cache/ground0-work")
BUILD = Path("[REDACTED_SECRET:unix_home_path]/.cache/ground0-build")
SHIP = Path("[REDACTED_SECRET:unix_home_path]/.cache/ground0-ship")
SLUG = "strassen-spectrum-dsi"
OLD = "95a08186b821f479bf15ef88b3dfe7e92b9ece90"

merged = json.loads((SHIP / "merged_math0.json").read_text())
assert len(merged) == 1, merged
m = merged[0]
assert m["slug"] == SLUG and m["repo"] == "Foundation-0/math0", m
sha = m["sha"]
assert len(sha) == 40 and all(c in "0123456789abcdef" for c in sha), sha
assert sha != OLD, "merged SHA must differ from the PR head"

entries = json.loads((WORK / "entries_all.json").read_text())
hits = [e for e in entries if e["slug"] == SLUG]
assert len(hits) == 1, len(hits)
e = hits[0]

repo = e["origin_repo"]
e["origin_commit_sha"] = sha
e["origin_commit_url"] = "https://github.com/%s/commit/%s" % (repo, sha)
e["origin_ref"] = "main"
e["merge_status"] = "on-main"
e["pull_request_url"] = None
e["author_date_utc"] = m["author_date_utc"]
e["committer_date_utc"] = m["committer_date_utc"]
e["original_published_utc"] = m["author_date_utc"]
e["key_file_permalinks"] = [
    "https://github.com/%s/blob/%s/%s" % (repo, sha, f) for f in e["key_files"]
]

tail = ("Squash-merged to main as %s at %s after an approving review; all CI checks "
        "green on the audited pull-request head." % (sha, m["merged_at_utc"]))
if "Squash-merged to main as" not in e["verification_summary"]:
    e["verification_summary"] = e["verification_summary"].rstrip() + " " + tail

assert OLD not in json.dumps(e), "stale PR-head SHA still present in entry"
(WORK / "entries_all.json").write_text(json.dumps(entries, indent=1, ensure_ascii=False) + "\n")
print("entry promoted ->", sha, m["author_date_utc"], m["committer_date_utc"], flush=True)

r = subprocess.run([sys.executable, "-I", "-B", str(WORK / "build_tree.py")],
                   capture_output=True, text=True, cwd=str(WORK))
print(r.stdout.strip(), flush=True)
if r.returncode != 0:
    print(r.stderr, flush=True)
    sys.exit(1)
