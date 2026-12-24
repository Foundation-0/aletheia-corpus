#!/usr/bin/env python3
"""Fetch per-commit diffs of non-merge commits after CR for all 26 PRs."""
import json, subprocess, os

REPO = "Foundation-0/math0"
data = json.load(open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_cr_audit26_raw.json"))
outdir = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/fixdiffs26"
os.makedirs(outdir, exist_ok=True)

# need full commit list with parents: re-fetch commits per PR
for e in data:
    n = e["number"]
    cr = e.get("cr")
    if not cr:
        continue
    cr_sha = cr["commit_id"]
    r = subprocess.run(["gh","api",f"repos/{REPO}/pulls/{n}/commits","--paginate"],
                       capture_output=True, text=True)
    commits = json.loads(r.stdout)
    if isinstance(commits, dict):
        print(f"#{n}: commits fetch fail"); continue
    shas = [c["sha"] for c in commits]
    if cr_sha not in shas:
        print(f"#{n}: cr_sha {cr_sha[:10]} not in commit list!"); continue
    i = shas.index(cr_sha)
    after = commits[i+1:]
    lines = []
    for c in after:
        sha = c["sha"]
        msg = c["commit"]["message"].splitlines()[0]
        # fetch full commit with files
        r2 = subprocess.run(["gh","api",f"repos/{REPO}/commits/{sha}"],
                            capture_output=True, text=True)
        if r2.returncode != 0:
            lines.append(f"COMMIT {sha[:10]} {msg}\n  FETCH FAIL"); continue
        d = json.loads(r2.stdout)
        parents = [p["sha"][:10] for p in d["parents"]]
        lines.append(f"COMMIT {sha[:10]} parents={parents} {msg}")
        for f in d.get("files", []):
            lines.append(f"  FILE {f['status']} {f['filename']} (+{f['additions']}/-{f['deletions']})")
            patch = f.get("patch","")
            if patch:
                lines.append("  PATCH:\n" + "\n".join("    "+l for l in patch.splitlines()))
    with open(f"{outdir}/{n}.txt","w") as f:
        f.write("\n".join(lines))
    nfiles = sum(1 for l in lines if l.startswith("  FILE"))
    print(f"#{n}: {len(after)} commits after CR, {nfiles} file-changes -> {outdir}/{n}.txt")
