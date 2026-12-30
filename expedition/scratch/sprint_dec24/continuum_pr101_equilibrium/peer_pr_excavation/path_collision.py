import json
OUT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/raw"
sets={}
for tag in ["continuum_101","continuum_102","continuum_103","continuum_104"]:
    files=json.load(open(f"{OUT}/{tag}_files.json"))
    sets[tag]={f["filename"] for f in files}
for a in sets:
    for b in sets:
        if a<b:
            inter=sets[a]&sets[b]
            print(a,b,"COLLISIONS:",len(inter), sorted(inter))
print("TOTAL distinct paths:",len(set().union(*sets.values())))
for tag,s in sets.items(): print(tag,len(s))
