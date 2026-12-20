#!/usr/bin/env python3
"""Fetch compare diffs cr_sha...head_sha for all 26 PRs."""
import json, subprocess, os

REPO = "Foundation-0/math0"
data = json.load(open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_cr_audit26_raw.json"))
outdir = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/diffs26"
os.makedirs(outdir, exist_ok=True)

for e in data:
    n = e["number"]
    cr = e.get("cr")
    if not cr:
        print(f"#{n}: no CR"); continue
    cr_sha = cr["commit_id"]
    head = e["head_sha"]
    r = subprocess.run(["gh","api",f"repos/{REPO}/compare/{cr_sha}...{head}"],
                       capture_output=True, text=True)
    if r.returncode != 0:
        print(f"#{n}: COMPARE FAIL {r.stderr.strip()[:200]}"); continue
    d = json.loads(r.stdout)
    with open(f"{outdir}/{n}.json","w") as f:
        json.dump(d, f)
    files = [(f["filename"], f["status"], len(f.get("patch",""))) for f in d["files"]]
    print(f"#{n}: {d['status']} ahead={d['ahead_by']} files={len(files)}")
    for fn, st, pl in files:
        print(f"    {st} {fn} (patch {pl} chars)")
