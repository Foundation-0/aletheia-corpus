import runpy,statistics as st
from pathlib import Path
v=runpy.run_path("receipt.py")
p,table,read,pm=v["p"],v["table"],v["read"],v["pm"]
api=v["v"]
p("# Measured results\n")
p(Path("quant_notes.md").read_text())
for model,n in (("qwen",4096),("gemma",16384)):
    d=read(model)
    rows=api["quant"](d,n)
    p("### "+model.title()+"\n")
    table("Format Bits α PPL KL Top1% Top5% σ Entropy T* Calibrated Matched Ratio Residual",[[name,*[v['fmt'](x,5 if i in (3,12) else 4) for i,x in enumerate(r[:13])]] for name,r in rows.items()])
    if model=='qwen':
        table("Format tok/s tok/J",[[name,round(r[-2],2),round(r[-1],4)] for name,r in rows.items() if r[-1]])
p("## Recurrent models\n")
p(Path("loop_notes.md").read_text())
rows=[]
seeds=[]
bounds=[]
for a in "ABC":
    res=[]
    for seed in (11,22,33):
        k=f"{a}{seed}"
        d=read("loops-"+k)
        x=api["loop"](k,d)
        res.append(x)
        t=d["test"]
        bounds.append([k,f'{d["spectral"]:.3f}',*[f"{n:.6f}" for n in t["rho_max"]],*[b["certified"] for b in t["bound"]]])
        for policy,r in x.items():
            g=d['gates'][policy]["best"]
            seeds.append([k,policy,g['k'],f"{g['tau']:.8g}",g['flips'],r[3],f'{r[5]:.3f}',r[6],f'{r[11]:.3f}',f'{r[12]:.3f}'])
    cols=list(zip(*(r['strict'] for r in res)))
    rows.append([a,"fixed",*[pm(cols[i],n) for i,n in [(0,2),(1,2),(2,4),(7,1),(8,2)]],'1','1'])
    for policy in ('strict','budget'):
        cols=list(zip(*(r[policy] for r in res)))
        rows.append([a,policy,'·','·','·',*[pm(cols[i],n) for i,n in [(9,1),(10,2),(11,3),(12,3)]]])
table('Arm Rule PPL4 PPL8 Ratio tok/s tok/J Speed Efficiency',rows)
table('Run Rule Pass Threshold ValFlips TestFlips LivePass Match/1024 Speed Efficiency',seeds)
p('The spectral norm includes the readout scaling for C. Each ratio is the largest observed step length relative to the preceding one on the test set. The last columns count how many of 4,096 margins exceeded the bound at each pass. None of those positions flipped.\n')
table("Run Norm Max2/1 Max3/2 Max4/3 Certified1 Certified2 Certified3",bounds)
p(Path("dory_notes.md").read_text())
d=read("dory")
p(f"The reference scored {d['test']['reference']:.3f} PPL on the isolated probe.\n")
table('Map Match/512 PPL KL',[[k,x['matches'],round(x['ppl'],3),round(x['kl'],5)] for k,x in d['test']['bridges'].items()])
rows,cache=api["dory"](d)
table("Rule Live/384 Replay/384 Exit% tok/s tok/J PeakMiB PPL KL Forced/512",[[k,*[round(x,5) for x in r]] for k,r in rows.items()])
table("Changed Flips/64 KL",[[k,r[0],round(r[1],6)] for k,r in cache.items()])
p(api["DISCLAIMER"])
Path("deliverable/RESULTS.md").write_text(''.join(v["lines"]))
