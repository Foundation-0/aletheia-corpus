import json,statistics as st
d=json.load(open("deliverable/results/single-direct.json"))
for seed,b in d.items():
 a,f=[[st.median(r[k] for r in b["runs"] if r["name"]==n) for k in ("tps","energy_tok_per_j")] for n in ["adaptive","fixed"]]
 print(seed,a[0]/f[0],a[1]/f[1])
