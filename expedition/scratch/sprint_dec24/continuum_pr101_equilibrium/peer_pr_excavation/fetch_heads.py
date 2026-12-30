#!/usr/bin/env python3
"""Fetch full raw text of every file in PRs 102 and 104 at their head SHAs."""
import json, os, subprocess, sys
OUT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation"
RAW=os.path.join(OUT,"raw")
FILES=os.path.join(OUT,"heads")
os.makedirs(FILES, exist_ok=True)

def fetch(repo, sha, path):
    url=f"repos/Foundation-0/{repo}/contents/{path}?ref={sha}"
    p=subprocess.run(["gh","api","-H","Accept: application/vnd.github.raw",url],capture_output=True,text=True)
    if p.returncode!=0:
        print("ERR",url,p.stderr.strip()[:300],file=sys.stderr)
        return None
    return p.stdout

for tag in ["continuum_102","continuum_104"]:
    pr=json.load(open(f"{RAW}/{tag}_pr.json"))
    fl=json.load(open(f"{RAW}/{tag}_files.json"))
    sha=pr["head"]["sha"]
    repo=pr["base"]["repo"]["name"]
    d=os.path.join(FILES,tag)
    os.makedirs(d,exist_ok=True)
    for f in fl:
        path=f["filename"]
        content=fetch(repo,sha,path)
        if content is None: continue
        dest=os.path.join(d,path)
        os.makedirs(os.path.dirname(dest),exist_ok=True)
        with open(dest,"w") as fp: fp.write(content)
        lines=content.count("\n")+(0 if content.endswith("\n") else 1)
        print(f"{tag} {path} bytes={len(content)} lines={lines} api_additions={f['additions']} status={f['status']} sha={f['sha'][:12]}")
