#!/usr/bin/env python3
"""Bulk SOP-9 excavation: branches, open/closed PRs, open issues for all public repos."""
import json, subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor

RAW = os.path.dirname(os.path.abspath(__file__))

def gh(endpoint, out):
    path = os.path.join(RAW, out)
    if os.path.exists(path):
        return
    r = subprocess.run(["gh", "api", endpoint], capture_output=True, text=True)
    if r.returncode == 0 and r.stdout.strip():
        with open(path, "w") as f:
            f.write(r.stdout)
    else:
        with open(path + ".err", "w") as f:
            f.write(r.stderr[:500])

def job(repo):
    owner, name = repo.split("/")
    safe = f"{owner}__{name}"
    gh(f"repos/{repo}/branches?per_page=100", f"branches_{safe}.json")
    gh(f"repos/{repo}/pulls?state=open&per_page=50", f"pulls_open_{safe}.json")
    gh(f"repos/{repo}/pulls?state=closed&sort=updated&direction=desc&per_page=15", f"pulls_closed_{safe}.json")
    gh(f"repos/{repo}/issues?state=open&sort=updated&per_page=20", f"issues_open_{safe}.json")
    return repo

repos = []
for f in ["repos_1337isnot1337.json", "repos_0thernes.json",
          "repos_0thernes_p2.json", "repos_0thernes_p3.json"]:
    p = os.path.join(RAW, f)
    if os.path.exists(p):
        repos += [r["full_name"] for r in json.load(open(p))]
repos = sorted(set(repos))
# external repos with activity by our users
extra = ["mack-dot/bsd-further", "FarzanAhmedHossain/solved-conjectures",
         "teorth/optimizationproblems", "lefttosolve2/open-math-agents"]
repos = sorted(set(repos + extra))
print(f"{len(repos)} repos to excavate", flush=True)
with ThreadPoolExecutor(max_workers=8) as ex:
    for i, r in enumerate(ex.map(job, repos)):
        if i % 25 == 0:
            print(f"  {i}/{len(repos)} {r}", flush=True)
print("DONE", flush=True)
