from pathlib import Path
import json,statistics as st
for path in sorted(Path("deliverable/results").glob("ssclv-*.json")):
 if "nvml" in path.name:continue
 d=json.loads(path.read_text())
 rows=d["runs"]
 for name in dict.fromkeys(r["name"] for r in rows):
  group=[r for r in rows if r["name"]==name]
  speed=st.mean(r["tps"] for r in group)
  if name=="fixed":
   print(path.name,round(speed,4))
   continue
  cycles=[c for r in group for c in r['cycles']]
  g=group[0]['gamma']
  ac=st.mean(c['accepted'] for c in cycles)
  p=[st.mean(z) for z in zip(*(c['ms'] for c in cycles))]
  print(name,len(group),round(speed,3),round(ac/g,3),*[round(z,2) for z in p], "best",round(1000*(g+1)/sum(p),2))
