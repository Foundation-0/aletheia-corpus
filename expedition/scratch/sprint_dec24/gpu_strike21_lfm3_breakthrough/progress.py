from pathlib import Path
import json
r=Path("deliverable/results")
def rec(k):return json.loads((r/(k+".json")).read_text())
a,m=rec("A"),rec("M2")
for f in ["v1","M2","M2+R","GS_S1","M2_damp","M3_damp","LUT_global","GS_S1_1.0","M3_damp_1.0","LUT_per_proj","LUT_fixed"]:
 if not (r/(f+".json")).exists():continue
 x=rec(f)
 print(f,"KL deltas",["%+.9f"%(x[k]["kl"]-m[k]["kl"]) for k in x],"ppl",["%.6f"%x[k]["ppl"] for k in x],"vs M2",sum(u["kl"]<v["kl"] for k in x for u,v in zip(x[k]["windows"],m[k]["windows"])))
 if f=="M2+R":
  def improve(y):return sum((a[k]["kl"]-y[k]["kl"])*a[k]["targets"] for k in y)
  print("retention",[(a[k]["kl"]-x[k]["kl"])/(a[k]["kl"]-m[k]["kl"]) for k in x],improve(x)/improve(m))
