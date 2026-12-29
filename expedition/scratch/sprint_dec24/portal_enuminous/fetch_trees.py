#!/usr/bin/env python3
import json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor, as_completed
RAW="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw"
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE="1")
repos=["Monolithic-Zoo-Lean4","EFMW_Post156_Zoo_Audit","Monolithic-102-Zoo-Lean4","Nightengale-Full-Zoo-Audit","Cadence-Zoo-Evidence","Zoo-Monster","papers","Monolithic_Zoo_Run","Boardy-Monolithic-Lean4-Zoo"]
def tree(r):
    p=subprocess.run(["gh","api",f"repos/enuminous/{r}/git/trees/main?recursive=1"],capture_output=True,text=True,env=ENV)
    if p.returncode!=0:
        return r, "ERR "+p.stderr[:200]
    d=json.loads(p.stdout)
    with open(f"{RAW}/tree_{r}.json","w") as f: json.dump(d,f,indent=1)
    return r, len(d.get("tree",[]))
with ThreadPoolExecutor(max_workers=6) as ex:
    for f in as_completed([ex.submit(tree,r) for r in repos]):
        print(f.result(),flush=True)
