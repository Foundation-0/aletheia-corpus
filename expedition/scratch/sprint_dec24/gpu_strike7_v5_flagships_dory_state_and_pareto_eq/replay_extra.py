from pathlib import Path
p=Path("deliverable/src/replay.py")
x=p.read_text()
x=x.replace('def main():','''def batch_results():
    results=[]
    traces=[]
    for seed in (11,22,33):
        d=load(f"compact-{seed}")
        check(d["quality"]==load(f"tasks-{seed}")["arms"]["B"]["quality"],"batch training")
        check(sorted(d["permutation"])==list(range(2048)) and d["batch"]==512,"batch shape")
        fixed,active=[[t for t in d["runs"] if t["name"]==key] for key in ("fixed","adaptive")]
        check(len(fixed)==len(active)==5,"repeat count")
        for r in d["runs"]:
            check(r["tokens"]==2048*d["repeats"] and len(r["pred"])==len(r["passes"])==2048,"batch size")
        f,g=rates(fixed)
        a,b=rates(active)
        match=min(same(x["pred"],y["pred"]) for x,y in zip(fixed,active))
        accuracy=min(same(t["pred"][1::2],d["quality"]["4"]["pred"][1::2]) for t in active)
        easy,hard=[stats.mean(v for t in active for v in t["passes"][j::2]) for j in (0,1)]
        results.append([seed,f"{f:.2f}",f"{g:.4f}",f"{a:.2f}",f"{b:.4f}",match,accuracy,f"{easy:.3f}",f"{hard:.3f}",f"{a/f:.5f}",f"{b/g:.5f}",verdict(min(a/f,b/g)>=1.25 and match>=2038 and easy<hard)])
        traces.extend(d["runs"])
    print("### Mixed batches of 512")
    table("Seed Fixed/s Fixed/J Adaptive/s Adaptive/J Match HardMatch EasyK HardK Speed Efficiency Timing",results)
    return [board("compact-batch",traces)]

def cross():
    q=load("quality-hybrid")
    d=load("cross")
    check(q["splits"]==d["splits"],"cross inputs")
    rows=[]
    for key in ("v5","allv5"):
        t=d[key]
        u,v,k,p,f,o=[sum(col)/2048 for col in zip(*t["windows"])]
        for name,value in zip(("ppl","cal","kl","top1","top5"),(math.exp(u),math.exp(v),k,100*p,20*o)):
            near(t[name],value)
        rows.append([key,f"{math.exp(u):.5f}",f'{t["temperature"]:.6f}',f"{math.exp(v):.5f}",f"{k:.7f}",f"{100*p:.4f}",f"{20*o:.4f}",f"{100*f:.4f}"])
    print("### Follow-up weights on the original slice")
    table("Arm PPL T FitPPL KL Top1% Top5% Set5%",rows)
    return [board("cross-hybrid",[])]

def main():''')
x=x.replace('    print("## State continuity','    rows+=cross()\n    print("## State continuity').replace('    rows+=pipeline()','    rows+=pipeline()\n    rows+=batch_results()')
p.write_text(x)
