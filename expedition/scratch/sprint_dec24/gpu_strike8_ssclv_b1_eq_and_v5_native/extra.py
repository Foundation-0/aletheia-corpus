p='deliverable/src/replay.py'
s=open(p).read().replace('def ranks(values):','''def fusion():
    key="fusion-hybrid"
    r=load(key)
    prev=load("decode-hybrid")
    check(r["prompt"]==prev["prompt"],"common prompt")
    rows=[]
    for arm in ("native","v5"):
        a=[x for x in r["runs"] if x["arm"]==arm]
        check(len(a)==6 and all(x["ids"]==a[0]["ids"] for x in a),"repeat")
        ref=next(x for x in prev["runs"] if x["arm"]==("v4" if arm=="native" else arm))
        speed,eff=rates(a)
        if arm=="native":
            s,e=speed,eff
        rows.append([arm,same(ref["ids"],a[0]["ids"]),f"{speed:.6f}",f"{eff:.7f}",f"{speed/s:.6f}",f"{eff/e:.6f}"])
    print("## Release loader check")
    table("Arm Matches tok/s tok/J Speed Efficiency",rows)
    print(f"Byte-sign comparison **{verdict(speed/s>=.995 and eff/e>=.995)}** at the same 0.995 floor.\\n")
    boards.append(board(key,r["runs"]))


def single():
    key="single-direct"
    d=load(key)
    runs=[]
    rows=[]
    for seed in ("11","22","33"):
        orig=load("equilibrium-"+seed)
        a=orig["batches"]["1"]
        b=d[seed]
        check(a["order"]==b["order"],"reproduction order")
        labels=[t[-1] for t in orig["test"]]
        perf=[]
        pred=[]
        for name in ("shallow","fixed","adaptive"):
            ref=next(t for t in a["runs"] if t["name"]==name)
            group=[t for t in b["runs"] if t["name"]==name]
            check(len(group)==5 and all(t["pred"]==ref["pred"] and t.get("depth")==ref.get("depth") for t in group),"dispatcher agreement")
            perf.extend(rates(group))
            pred.append(group[0]["pred"])
            runs.extend(group)
        hard=[same(v[1::2],labels[1::2]) for v in pred]
        flips=2048-same(pred[1],pred[2])
        speed,eff=perf[4]/perf[2],perf[5]/perf[3]
        rows.append([seed,*hard,flips,*[f"{v:.5f}" for v in perf],f"{speed:.6f}",f"{eff:.6f}",
                      verdict(flips==0 and hard[2]==1024 and hard[0]<hard[2] and min(speed,eff)>=1.25)])
    print("## Direct output at batch one")
    table("Seed S-hard Fixed-hard Exit-hard Flips S/s S/J Fixed/s Fixed/J Exit/s Exit/J Speed Efficiency Gate",rows)
    boards.append(board(key,runs))


def ranks(values):''').replace('    equilibrium()\n    language()', '    equilibrium()\n    single()\n    language()').replace('    quant("hybrid")\n','    quant("hybrid")\n    fusion()\n')
open(p,'w').write(s)
