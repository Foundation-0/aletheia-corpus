import json,hashlib
from pathlib import Path
d=Path("deliverable")
p=d/"results"
def get(k):
 return json.loads((p/(k+".json")).read_text())
a=get("audit")
s=get("selection")["result"]
k=("wiki","long","math","arc")
rows=a["arms"]
if a["quality_pass"] or a["winner"] is not None or s["best"]!="GS_S1":raise RuntimeError("recheck")
def delta(n,c,f):
 return {x:rows[n][x][f]-rows[c][x][f] for x in k}
def contrasts(n,c):
 u,v=get(n),get(c)
 wins={x:sum(i["kl"]<j["kl"] for i,j in zip(u[x]["windows"],v[x]["windows"],strict=True)) for x in k}
 return dict(arm=n,reference=c,wins=wins,win_count=sum(wins.values()),kl=delta(n,c,"kl"),ppl=delta(n,c,"ppl"),
             hyper_kl=s["hyper"][n]["kl"]-s["hyper"][c]["kl"],
             selection_kl=s["metrics"][n]["kl"]-s["metrics"][c]["kl"],
             selection_loss=s["metrics"][n]["loss"]-s["metrics"][c]["loss"])
out=dict(verdict="KEEP_M2_V2",freeze=a["freeze"],selection=s["best"],ranks=s["ranks"],gates=a["gates"],
    readout_selected=s["readout_selected"],cold_reload=False,decode_benchmark=False,
    staged=False,matched=[contrasts(n,"M2") for n in s["metrics"] if n!="M2"]+[contrasts("GS_S1","M2_damp"),contrasts("LUT_global","LUT_fixed"),contrasts("LUT_per_proj","LUT_fixed"),contrasts("LUT_per_proj","LUT_global")])
(p/"decision.json").write_text(json.dumps(out,indent=2)+"\n")
f=d/"README.md"
t=f.read_text().replace("The selection rows gave the lowest KL to GS_S1. The lowest combined score went to GS_S1.","Among eligible arms, GS_S1 had the lowest selection KL and combined score.")
t=t.replace("The shared table replaces the 16 constants", """Both damped Jacobi fits improved KL and perplexity on every test split. Neither beat M2 on selection. The [decision record](results/decision.json) gives the unrounded differences. The shared table beat M2 on selection KL but raised GSM8K perplexity by 0.002852. The release gates stopped the run before cold reload and decode timing.

The shared table replaces the 16 constants""") if "decision.json" not in t else t
f.write_text(t)
