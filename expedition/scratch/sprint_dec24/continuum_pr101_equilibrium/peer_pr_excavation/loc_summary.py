import json
OUT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/raw"
for tag in ["continuum_101","continuum_102","continuum_103","continuum_104","gravity_41","physics0_25"]:
    files=json.load(open(f"{OUT}/{tag}_files.json"))
    print(tag, "files",len(files), "additions",sum(f["additions"] for f in files), "deletions",sum(f["deletions"] for f in files), "changes",sum(f["changes"] for f in files))
