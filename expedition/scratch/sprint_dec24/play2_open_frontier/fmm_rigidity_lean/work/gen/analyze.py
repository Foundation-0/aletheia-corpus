import json, itertools
from fractions import Fraction as F
SRC='[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/'
d=json.load(open(SRC+'schemes/q444.json'))
for name in ['q336','q245','q347','q444b']:
    e=json.load(open(SRC+f'schemes/{name}.json')); print(name,e['shape'],e['rank'],e['ring'],
      {m: sorted({str(F(x)) for r in e[m] for x in r if F(x).denominator>1}) for m in 'UVW'})
r=[json.loads(l) for l in open(SRC+'results/rigidity.jsonl')]
print([x['file'] for x in r])
inv=[json.loads(l) for l in open(SRC+'results/invariants.jsonl')]
for x in inv: print(x.get('file'), list(x.keys()), str(x)[:400])
