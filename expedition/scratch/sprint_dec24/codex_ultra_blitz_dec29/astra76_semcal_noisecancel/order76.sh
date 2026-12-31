#!/usr/bin/env bash
# Localize order sensitivity to the observed neural scores or to the integer replay.
set -euo pipefail
cd "$(dirname "$0")"
CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B - <<'PY'
import sys,gzip,json,collections
sys.path.insert(0,"src")
from archive76 import cpu,need,read,OUT,REG,encode,DOC,pin,sha
cpu()
import numpy as np
import semcal
plan=read(REG)
all_cases=json.loads(gzip.decompress((OUT/"OUTPUTS.json.gz").read_bytes()))
docs={t["key"]:t for t in all_cases if t["key"].startswith(DOC+"/")}
w=np.load(OUT/"W_cal.npy",allow_pickle=False)
counts=collections.Counter()
changed=[]
for key,b in docs.items():
    if not key.endswith("/reversed"):
        continue
    a=docs[key.removesuffix("reversed")+"original"]
    counts["queries"]+=1
    need(a["graph"]==b["graph"] and a["query"]==b["query"],"graph")
    def scores(t):
        x=np.stack([semcal.features(o["logits"],len(o["logits"])==9) for o in t["observations"]])
        return semcal.predict(x,w).tolist()
    def sizes(t):
        size=plan["edges_per_batch"]
        ns=[len(o["hashes"]) for o in t["observations"]]
        return [sum(ns[j//size*size:j//size*size+size]) for j in range(len(ns))]
    sa,sb=scores(a),scores(b)[::-1]
    ba,bb=sizes(a),sizes(b)[::-1]
    for i,(v,u) in enumerate(zip(a["observations"],reversed(b["observations"]),strict=True)):
        need(v["hashes"]==u["hashes"],"reversed prompts")
        counts["aligned_edges"]+=1
        counts["different_batch_size"]+=int(ba[i]!=bb[i])
        counts["changed_raw_logits"]+=int(v["logits"]!=u["logits"])
    for left,right in zip(a["results"],b["results"],strict=True):
        need(left["offsets"]==right["offsets"][::-1],"offsets")
        arm=left["arm"]
        x,y=left["actions"],right["actions"][::-1]
        if x==y:
            need(left["answer"]==right["answer"] and left["isolated"]==right["isolated"],"state drift")
        if x!=y or left["answer"]!=right["answer"]:
            counts["answers_changed/"+arm]+=int(left["answer"]!=right["answer"])
            diffs=[]
            for i,(p,q) in enumerate(zip(x,y,strict=True)):
                if p!=q:
                    o=a["observations"][i]
                    other=b["observations"][-i-1]
                    row=dict(t=left["offsets"][i],actions=[p,q],batch_rows=[ba[i],bb[i]],
                             identical_inputs=pin(o["hashes"])==pin(other["hashes"]),
                             changed_logits=o["logits"]!=other["logits"])
                    if arm==plan["primary"]:
                        row["class_scores"]=[sa[i],sb[i]]
                    diffs.append(row)
            changed.append(dict(key=key,arm=arm,edits=diffs,answers=[left["answer"],right["answer"]]))
need(counts["queries"]==72,"DOC")
for arm,summary in read(OUT/"SUMMARY.json")["doc"].items():
    need(summary["order_flips"]==counts["answers_changed/"+arm],"answer parity")
sys.stdout.buffer.write(encode(dict(source=sha(OUT/"OUTPUTS.json.gz"),changes=changed,counts=counts,
                                    ledger_drift_at_fixed_actions=0,posthoc=True)))
PY
