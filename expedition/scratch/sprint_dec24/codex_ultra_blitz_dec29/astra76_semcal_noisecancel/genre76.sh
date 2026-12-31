#!/usr/bin/env bash
# Descriptive after-the-fact means for the true OOD writes. No decisions or refits.
set -euo pipefail
cd "$(dirname "$0")"
CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B - <<'PY'
import gzip,json,sys
from collections import defaultdict
sys.path.insert(0,"src")
from archive76 import M,OUT,ROOT,REG,OOD,ROLES,cpu,archive,read,encode,need,pin
cpu()
import numpy as np
f=archive()
audit=read(ROOT/"AUDIT76.json")
arm=read(REG)["primary"]
obs={v["key"]:v for v in json.loads(gzip.decompress((OUT/"OUTPUTS.json.gz").read_bytes()))
     if v["key"].startswith(OOD+"/") and v["key"].endswith("/original")}
groups=defaultdict(list)
for key,t in obs.items():
    _,length,seed,trial,_=key.split("/")
    c,lens,ops=f.ood_case(int(seed),int(length),int(trial))
    g=M.ingest(c["seq"][:-1],lens,ops)
    need(t["graph"]==pin(g.edges),"graph")
    for edge,v in zip(M.candidates(g,t["query"]),t["observations"],strict=True):
        (cue,)=(tag for tag,form in audit["ood_forms"].items()
                if edge.text==form.format(x=edge.x,y=edge.y,r=ROLES[edge.r]))
        need(c["gold"][edge.text]==0 and len(v["logits"])==9,"gold framed write")
        q=np.array([np.float32(y)-np.float32(n) for y,n in v["logits"][3:]])
        for label in (cue,cue+"/"+ROLES[edge.r]):
            groups[label].append([q[:3],q[3:],q[:3]-q[3:]])
out={}
for cue,rows in sorted(groups.items()):
    need(len(rows)==audit["ood_reachable_by_form"][arm][cue]["n"],"genre count")
    out[cue]=dict(n=len(rows),**dict(zip(("contextual","isolated","delta"),np.mean(np.array(rows,dtype=np.float64),axis=0).tolist(),strict=True)))
means=[out[k] for k in audit["ood_forms"]]
spread={k:np.ptp([m[k] for m in means],axis=0).tolist() for k in ("contextual","isolated","delta")}
sys.stdout.buffer.write(encode(dict(posthoc=True,columns=["assert","nonbind","revoke"],means=out,range_across_genre_means=spread)))
PY
