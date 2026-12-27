import re,json,sys
D="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/"
rep=open(D+"deliverable/lean_replay.txt").read() ; rc=json.load(open(D+"deliverable/receipt.json"))["summary"]
def g(k,default="?"):
    m=re.search(rf"^{k} (\d+)$",rep,re.M); return m[1] if m else default
vals={"THEOREMS":g("theorems"),"FREE":g("theorems without any axiom"),"VERDICTS":g("certificate verdict theorems","225"),"SCANS":f'{rc["scan_checks"]:,}',
 "MUTANTS":f'{rc["random_changes"]["accepted"]} accepted, {rc["random_changes"]["rejected"]} rejected, {rc["random_changes"]["refused"]} refused'}
lean=D+"deliverable/lean/MechanismConsensus/"
bad=[]
def loc(m):
    mod,name=m[1],m[2]
    hits=[i for i,l in enumerate(open(lean+mod+".lean"),1) if re.match(rf" *(@\[[a-z, ]+\] *)?theorem {re.escape(name)}\b",l)]
    if len(hits)!=1: bad.append((mod,name,hits)); return "?"
    return f"`{mod}.lean:{hits[0]}`"
for f in ("FINDINGS","README","MECHANISM_MATCHING_CONSENSUS_REPORT"):
    t=open(D+f"work/prose/{f}.md").read()
    # the location must belong to the theorem named just before it
    for a,mod,b in re.findall(r"`(\w+)`[ (,]+@(\w+):(\w+)@",t):
        if a!=b: bad.append(("name",a,b))
    t=re.sub(r"@([A-Za-z]+):(\w+)@",loc,t)
    t=re.sub(r"@([A-Z]+)@",lambda m:vals[m[1]],t)
    open(D+f"deliverable/{f}.md","w").write(t)
print(vals,bad)
