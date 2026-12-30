#!/usr/bin/env python3
"""Lossless T0 fetch of PR metadata, commits, files, comments, checks, diffs."""
import json, os, subprocess, sys

OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/raw"
os.makedirs(OUT, exist_ok=True)

def gh(*args, raw=False):
    cmd = ["gh", "api", *args]
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        print(f"ERR {' '.join(cmd)}: {p.stderr.strip()[:500]}", file=sys.stderr)
        return None if not raw else ""
    return p.stdout if raw else json.loads(p.stdout)

def paginate(path):
    out = []
    page = 1
    while True:
        d = gh(f"{path}&per_page=100&page={page}" if "?" in path else f"{path}?per_page=100&page={page}")
        if not isinstance(d, list) or not d:
            break
        out.extend(d)
        if len(d) < 100:
            break
        page += 1
    return out

def save(name, obj):
    with open(os.path.join(OUT, name), "w") as f:
        if isinstance(obj, (dict, list)):
            json.dump(obj, f, indent=2, ensure_ascii=False)
        else:
            f.write(obj)
    print(f"saved {name}: {len(obj) if hasattr(obj,'__len__') else '?'}")

PRs = [
    ("continuum", 101), ("continuum", 102), ("continuum", 103), ("continuum", 104),
    ("gravity", 41), ("physics0", 25),
]

for repo, num in PRs:
    tag = f"{repo}_{num}"
    pr = gh(f"repos/Foundation-0/{repo}/pulls/{num}")
    if pr: save(f"{tag}_pr.json", pr)
    commits = paginate(f"repos/Foundation-0/{repo}/pulls/{num}/commits")
    save(f"{tag}_commits.json", commits)
    files = paginate(f"repos/Foundation-0/{repo}/pulls/{num}/files")
    save(f"{tag}_files.json", files)
    comments = paginate(f"repos/Foundation-0/{repo}/issues/{num}/comments")
    save(f"{tag}_issue_comments.json", comments)
    rev = gh(f"repos/Foundation-0/{repo}/pulls/{num}/reviews?per_page=100")
    save(f"{tag}_reviews.json", rev or [])
    revc = paginate(f"repos/Foundation-0/{repo}/pulls/{num}/comments")
    save(f"{tag}_review_comments.json", revc)
    checks = gh(f"repos/Foundation-0/{repo}/commits/{pr['head']['sha']}/check-runs?per_page=100") if pr else None
    save(f"{tag}_check_runs.json", checks)
    statuses = gh(f"repos/Foundation-0/{repo}/commits/{pr['head']['sha']}/statuses?per_page=100") if pr else None
    save(f"{tag}_statuses.json", statuses)
    diff = gh(f"repos/Foundation-0/{repo}/pulls/{num}", raw=True)
    save(f"{tag}.diff", diff)
    print(f"=== {tag} HEAD={pr['head']['sha'] if pr else '?'} files={len(files)} commits={len(commits)} issue_comments={len(comments)} reviews={len(rev or [])} review_comments={len(revc)}")
