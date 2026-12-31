#!/usr/bin/env bash
# Supplementary CPU-only post-run analysis. No parameter selection or model calls.
set -euo pipefail
cd "$(dirname "$0")"
P="$HOME/.venvs/aletheia-gpu/bin/python3"
test -f phase2/VERDICT.json
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1; "$P" -I -B - <<'PY'
import sys,gzip,json
sys.path.insert(0,'src')
import archive75 as a
a.cpu()
import numpy as np
from collections import Counter,defaultdict
from fractions import Fraction as Q
import det_graph as d
import wedge_probe as w
from archive75 import M
out={}
def outputs(path):
 return json.loads(gzip.decompress((path/'OUTPUTS.json.gz').read_bytes()))
before={t['key']:t for t in outputs(a.PREV/'phase2')}
summary=defaultdict(Counter)
for t in outputs(a.OUT):
 h=before.pop(t['key'])
 a.need(h['graph']==t['graph'] and h['query']==t['query'],'historical parity')
 previous=Counter(o['input_sha'] for o in h['observations'] if o['kind']!='K4')
 current=Counter(o['input_sha'] for o in t['observations'] if o['kind']!='EDGE')
 a.need(not current-previous,'unmatched prompt')
 b,fix,ref=t['results']
 ids=[tuple(map(Q,o['logits'])) for o in t['observations'] if o['kind']=='ID']
 rot=iter(tuple(map(Q,o['logits'])) for o in t['observations'] if o['kind']=='ROT')
 n=0
 for row,x,y in zip(ids,fix['actions'],ref['actions'],strict=True):
  a.need(M.classify(M.cyclic([row],True))==M.ACTIONS[d.ACTIONS.index(x)],'identity')
  a.need(M.gated(row,lambda:[next(rot),next(rot)],M.LN2)==M.ACTIONS[d.ACTIONS.index(y)],'ln2')
  n+=int(M.uncertain(row,M.LN2))
 a.need(next(rot,None) is None and n==len(ref['fallback']),'lazy')
 k=t['key'].split('/')[-1]
 summary[k].update(queries=1,identity=len(ids),rotations=2*n,fallbacks=n,shared_control_prompt_hashes=current.total(),pairs=0)
a.need(not before,'missed trial')
out['legacy_operator_recheck']=summary
z=np.load(a.OUT/'synthetic_features.npy',allow_pickle=False)
p=np.load(a.OUT/'W_edge.npy',allow_pickle=False)
data=a.read(a.ROOT/'SYNTHETIC75.json')
scores=w.predict(z,p).argmax(1)
for k,start in [('train',0),('val',720)]:
 labels=np.array([r['label'] for r in data[k]])
 pred=scores[start:start+len(labels)]
 out[k+'_synthetic_true_by_predicted']=np.bincount(3*labels+pred,minlength=9).reshape(3,3).tolist()
out['class_order']=d.ACTIONS
out['posthoc']=True
out['trace']=a.sha(a.OUT/'OUTPUTS.json.gz')
out['scope']='Compare archived graph/query and control prompt hash multiplicities. Reapply ASTRA-74 FIXED and MGC3(ln 2) algebra to ASTRA-75 observed logits. Synthetic confusion uses stored FP32 features and head.'
# Only clean OOD trials. Join the three generator forms without using any test result to fit a rule.
f=a.archive()
traces={t['key']:t for t in outputs(a.OUT) if t["key"].startswith(a.OOD+"/") and t["key"].endswith("/original")}
forms=[(cue,frame) for kind,cue,frame in f.O.forms('new')[:38] if kind=='plain']
groups=defaultdict(Counter)
for length in a.LENGTHS:
 for seed in f.SEEDS:
  for i in range(24):
   c,lens,ops=f.ood_case(seed,length,i)
   t=traces.pop(f"{a.OOD}/{length}/{seed}/{i}/original")
   graph=M.ingest(c['seq'][:-1],lens,ops)
   a.need(t['graph']==a.pin(graph.edges),'OOD graph')
   case=f.S.trial(seed,length,i)
   mapping={frame.format(x=x,y=y,r=f.REL[r]):cue for x,r,y in case['facts'] for cue,frame in forms}
   edges=M.candidates(graph,t['query'])
   primary,fixed,ref=t['results']
   a.need([e.t for e in edges]==primary['offsets'],'OOD order')
   for e,act,reference in zip(edges,primary['actions'],ref['actions'],strict=True):
    a.need(c['gold'][e.text]==0,'OOD write')
    cue=mapping[e.text]
    for key in ('all',cue,'role/'+f.REL[e.r],cue+'/'+f.REL[e.r]):
     groups[key].update(n=1,reference_writes=int(reference==d.WRITE))
     groups[key][act]+=1
a.need(not traces and groups['all']['n']==876,'OOD coverage')
out['ood_reachable_by_form']=groups
out['ood_frames']=dict(forms)
import bisect
board=json.loads(gzip.decompress((a.OUT/'NVML.json.gz').read_bytes()))
times=[p[0] for p in board["trace"]]
gaps=sorted((y-x,x,y) for x,y in zip(times,times[1:]))
longest,left,right=gaps[-1]
overlaps=[]
bins=defaultdict(list)
interval_counts=Counter()
for key,span in board["meters"].items():
 (begin,end),=span["intervals"]
 if end[0]>left and begin[0]<right:
  overlaps.append(key)
 pts=[begin[0]]+times[bisect.bisect_right(times,begin[0]):bisect.bisect_left(times,end[0])]+[end[0]]
 tag="synthetic" if key=="synthetic" else "controls" if key.endswith("/controls") else "original" if key.endswith("/original") else "other_primary"
 interval_counts[tag]+=len(pts)==2
 bins[tag].extend(y-x for x,y in zip(pts,pts[1:]))
out["polling"]=dict(longest_trace_gap_ns=longest,overlapping_spans=overlaps,trace_intervals_over_10ms=sum(x[0]>10000000 for x in gaps),intervals=len(gaps),p99_ns=gaps[len(gaps)*99//100][0],by_span_type={k:dict(max_gap_ns=max(v),endpoint_only=interval_counts[k],num_intervals=len(v),intervals_over_10ms=sum(x>10000000 for x in v)) for k,v in bins.items()})
sys.stdout.buffer.write(a.encode(out))
PY
