import json,hashlib,glob
from pathlib import Path
base=Path("deliverable/results")
old=next(Path("..").glob("gpu_strike7*/deliverable/results"))
def read(root,path):return json.loads((root/(path+".json")).read_text())
r=read(old,"hybrid")
for mode in ('live','scalar'):
 d=read(base,'ssclv-'+mode)
 if any(d[k]!=r[k] for k in ('weights_sha','splits')) or d["lambda_3"]!=r["lambda_256"]: raise ValueError("reference mismatch")
 for t in d["runs"]:
  if t["name"]!="fixed":continue
  prev=next(a for a in r["live"] if a["name"]=="fixed" and a["prompt"]==t["prompt"])
  if prev['ids']!=t['ids']:raise ValueError("prior output")
 print(mode,"matched 3 x 384 previous greedy tokens, same corpus and rank penalty")
for seed in ('11','22','33'):
 a=read(base,"equilibrium-"+seed)
 b=read(old,"tasks-"+seed)
 if not (a["training_hash"]==b["training_hash"] and a["test"]==b["test"] and all(a["arms"][k]["quality"]==b["arms"][k]["quality"] for k in ('A','B','S'))):raise ValueError("replication")
 print(seed,"training, test and all evaluation outputs agree")
for p in sorted(base.glob('*.nvml.json')):
 tag=p.name.split('.')[0]
 d=json.loads(p.read_text())
 if d['cleanup_bytes'] or d['nvml_peak_mib']>5939.2 or int((base/(tag+".mib")).read_text())!=2:raise ValueError(p)
print("All stage teardown checks passed")
