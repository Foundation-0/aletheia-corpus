from pathlib import Path
import json
p=Path('deliverable/results/ssclv-scalar.json')
if p.exists():
 d=json.loads(p.read_text())
 print('runs',len(d['runs']),d.get('first_commit'))
 if 'screen' in d:
  r=d['screen']
  print("p2",sum(c["accepted"] for c in r["cycles"]),4*len(r["cycles"]))
 for r in d['runs'][-3:]:
  q=d["runs"][r["prompt"]]
  print(r["name"],r["rep"],r["prompt"],round(r["tps"],5),len(r.get("cycles",[])),sum(a==b for a,b in zip(r["ids"],q["ids"])),r["state"]==q["state"])
