#!/usr/bin/env python3
"""Resumable paginator: appends compact PR/branch records as JSONL per page."""
import json
import os
import subprocess
import sys
import time

REPO = "repos/facebookresearch/atlas-lean"
OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean"


def gh(endpoint):
    for attempt in range(5):
        r = subprocess.run(["gh", "api", endpoint], capture_output=True, text=True)
        if r.returncode == 0:
            return json.loads(r.stdout)
        err = r.stderr.strip()
        if "rate limit" in err.lower():
            time.sleep(60)
            continue
        sys.stderr.write(f"ERR {endpoint}: {err[:200]}\n")
        return None
    return None


def compact_pr(p):
    return {
        "number": p["number"],
        "title": p["title"],
        "user": p["user"]["login"],
        "state": p["state"],
        "draft": p.get("draft", False),
        "created_at": p["created_at"],
        "updated_at": p["updated_at"],
        "closed_at": p.get("closed_at"),
        "merged_at": p.get("merged_at"),
        "head": p["head"]["ref"],
        "base": p["base"]["ref"],
        "labels": [l["name"] for l in p.get("labels", [])],
        "body": (p.get("body") or "")[:600],
    }


def fetch_pages(endpoint_fn, max_pages, out_path, compact, done_path):
    done = set()
    if os.path.exists(done_path):
        with open(done_path) as f:
            done = set(int(line) for line in f if line.strip())
    mode = "a" if done else "w"
    out = open(out_path, mode)
    dfile = open(done_path, "a")
    total = 0
    for page in range(1, max_pages + 1):
        if page in done:
            continue
        data = gh(endpoint_fn(page))
        if data is None:
            sys.stderr.write(f"page {page} failed, stopping\n")
            break
        if not data:
            break
        for x in data:
            out.write(json.dumps(compact(x), separators=(",", ":")) + "\n")
        out.flush()
        dfile.write(f"{page}\n")
        dfile.flush()
        total += len(data)
        if page % 20 == 0:
            sys.stderr.write(f"{out_path}: page {page}, +{total} this run\n")
        if len(data) < 100:
            break
    out.close()
    dfile.close()
    sys.stderr.write(f"DONE {out_path}\n")


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "open"):
        fetch_pages(
            lambda p: f"{REPO}/pulls?state=open&per_page=100&page={p}",
            240,
            f"{OUT}/open_prs.jsonl",
            compact_pr,
            f"{OUT}/.open_done",
        )
    if which in ("all", "closed"):
        fetch_pages(
            lambda p: f"{REPO}/pulls?state=closed&sort=updated&direction=desc&per_page=100&page={p}",
            3,
            f"{OUT}/merged_prs.jsonl",
            compact_pr,
            f"{OUT}/.closed_done",
        )
    if which in ("all", "branches"):
        fetch_pages(
            lambda p: f"{REPO}/branches?per_page=100&page={p}",
            30,
            f"{OUT}/branches.jsonl",
            lambda b: {"name": b["name"], "sha": b["commit"]["sha"][:10]},
            f"{OUT}/.branches_done",
        )


main()
