#!/usr/bin/env python3
"""Check orda-aska PRs and branches across the five repos in the last 24h."""
import subprocess, json, datetime
REPOS=["continuum","gravity","physics0","definition","math0"]
CUT=datetime.datetime(2026,12,28,8,0,0,tzinfo=datetime.timezone.utc)  # >24h before 2026-12-29T09:40Z
def gh(path):
    p=subprocess.run(["gh","api",path],capture_output=True,text=True)
    return json.loads(p.stdout) if p.returncode==0 else None
for r in REPOS:
    print("="*70); print("REPO",r)
    prs=gh(f"repos/Foundation-0/{r}/pulls?state=all&per_page=100&sort=created&direction=desc") or []
    for p in prs:
        if p["user"]["login"]=="orda-aska" and p["created_at"]>CUT.isoformat():
            print("  PR",p["number"],p["created_at"],p["updated_at"],"draft",p["draft"],"head",p["head"]["sha"][:12],p["title"])
    brs=gh(f"repos/Foundation-0/{r}/branches?per_page=100") or []
    for b in brs:
        c=b.get("commit",{}).get("commit",{}).get("committer",{}).get("date","")
        if c>CUT.isoformat():
            print("  BRANCH",b["name"],c,b["commit"]["sha"][:12], b.get("commit",{}).get("author",{}).get("login","?"))
