from pathlib import Path
f=Path("deliverable/src/replay.py")
x=f.read_text()
x=x.replace('d=load("decode-"+mode)["runs"]','d=load("decode-"+("hybrid" if mode=="robust" else mode))["runs"]').replace('base="v4" if mode=="hybrid" else "v3"','base="v3" if mode=="dense" else "v4"')
x=x.replace('runs=[x for x in d if x["arm"]==key]','''tag={"v5":"robust","allv5":"expanded"}.get(key,key) if mode=="robust" else key
        runs=[x for x in d if x["arm"]==tag]''')
x=x.replace('    return [board("quality-"+mode,[]),board("decode-"+mode,d)]','''    records=[board("quality-"+mode,[])]
    if mode!="robust": records.append(board("decode-"+mode,d))
    if mode!="dense":
        native=[x for x in d if x["arm"]=="native"]
        check(len(native)==5 and all(len(x["ids"])==64 for x in native),"native")
        speed,eff=rates(native)
        print(f"Original byte signs gave {speed:.4f} tok/s and {eff:.6f} tok/J. Matched and expanded v5 achieved {speeds['v5']/speed:.5f}× and {speeds['allv5']/speed:.5f}× that speed.\\n")
    return records''')
x=x.replace('def main():','''def device():
    all_runs=[]
    rows=[]
    for seed in (11,22,33):
        item=load("device-"+str(seed))
        orig=load("tasks-"+str(seed))["arms"]["B"]
        check(item["quality"]==orig["quality"],"replication")
        runs=item["runs"]
        check(len(runs)==len(orig["runs"])==10,"repeats")
        for x,y in zip(runs,orig["runs"]):
            check(all(x[k]==y[k] for k in ("passes","pred","name")),"dispatch")
        fixed,active=[[t for t in runs if t["name"]==key] for key in ("fixed","adaptive")]
        f,g=rates(fixed)
        a,b=rates(active)
        match=min(same(x["pred"],y["pred"]) for x,y in zip(fixed,active))
        rows.append([seed,f"{f:.3f}",f"{g:.5f}",f"{a:.3f}",f"{b:.5f}",match,f"{a/f:.5f}",f"{b/g:.5f}",verdict(min(a/f,b/g)>=1.25 and match>=2038)])
        all_runs.extend(runs)
    print("### Device dispatch")
    table("Seed Fixed/s Fixed/J Adaptive/s Adaptive/J Match Speed Efficiency Timing",rows)
    return [board("device-branch",all_runs)]

def main():''')
x=x.replace('for mode in ("hybrid","dense"):', 'for mode in ("hybrid","dense","robust"):').replace('print("## Quantization on the "+mode+" backbone\\n")','print("## Hybrid follow-up\\n" if mode=="robust" else "## Quantization on the "+mode+" backbone\\n")').replace('    rows+=tasks()','    rows+=tasks()\n    rows+=device()')
f.write_text(x)
