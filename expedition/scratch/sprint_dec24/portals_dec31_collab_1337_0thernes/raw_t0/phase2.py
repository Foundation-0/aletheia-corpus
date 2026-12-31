#!/usr/bin/env python3
"""Fetch recent commits for all repos + shallow-clone priority repos for content inspection."""
import json, subprocess, os
from concurrent.futures import ThreadPoolExecutor

RAW = os.path.dirname(os.path.abspath(__file__))
CLONES = os.path.join(os.path.dirname(RAW), "clones")
os.makedirs(CLONES, exist_ok=True)

def gh(endpoint, out):
    path = os.path.join(RAW, out)
    if os.path.exists(path):
        return
    r = subprocess.run(["gh", "api", endpoint], capture_output=True, text=True)
    if r.returncode == 0 and r.stdout.strip():
        open(path, "w").write(r.stdout)
    else:
        open(path + ".err", "w").write(r.stderr[:300])

repos = []
for f in ["repos_1337isnot1337.json", "repos_0thernes.json", "repos_0thernes_p2.json", "repos_0thernes_p3.json"]:
    p = os.path.join(RAW, f)
    if os.path.exists(p):
        repos += [r["full_name"] for r in json.load(open(p))]
repos = sorted(set(repos))

def job(repo):
    safe = repo.replace("/", "__")
    gh(f"repos/{repo}/commits?per_page=5", f"commits_{safe}.json")
    return repo

with ThreadPoolExecutor(max_workers=8) as ex:
    for i, r in enumerate(ex.map(job, repos)):
        if i % 50 == 0:
            print(f"commits {i}/{len(repos)}", flush=True)
print("COMMITS DONE", flush=True)

PRIORITY = [
    "1337isnot1337/solved-conjectures", "1337isnot1337/bsd-further",
    "1337isnot1337/DOPPLERGEIST", "1337isnot1337/stratopass",
    "1337isnot1337/conway-99", "1337isnot1337/matrix-mult-bounds",
    "1337isnot1337/pentagon-dissection", "1337isnot1337/cops",
    "0thernes/0thernes-research-archive", "0thernes/erdos-142-frontier-dossier",
    "0thernes/erdos142-folded-seam-25049", "0thernes/unsolved-mathematics",
    "0thernes/dales-zelazko-spectral-lab", "0thernes/weyl-magic-obstruction-frontier",
    "0thernes/fuglede-spectral-tiling-frontier", "0thernes/erdos-142-atlas",
    "0thernes/unsolved-problems-mega-atlas", "0thernes/HumanLean",
]
for repo in PRIORITY:
    dest = os.path.join(CLONES, repo.replace("/", "__"))
    if os.path.exists(dest):
        continue
    size = 0
    for f in ["repos_1337isnot1337.json", "repos_0thernes.json", "repos_0thernes_p2.json", "repos_0thernes_p3.json"]:
        p = os.path.join(RAW, f)
        if os.path.exists(p):
            for r in json.load(open(p)):
                if r["full_name"] == repo:
                    size = r["size"]
    filt = "--filter=blob:none" if size > 30000 else "--no-single-branch"
    depth = "1"
    cmd = ["git", "clone", "--depth", depth, filt, f"https://github.com/{repo}.git", dest]
    r = subprocess.run(cmd, capture_output=True, text=True)
    print(f"clone {repo}: rc={r.returncode} {r.stderr[-200:] if r.returncode else 'ok'}", flush=True)
print("ALL DONE", flush=True)
