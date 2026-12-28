import json,statistics as st
d=json.load(open('deliverable/results/dory.json'))
print(d.keys(),d.get('cache'))
for p in range(3):
 rows=[r for r in d.get('live',[]) if r['prompt']==p]
 if not rows:continue
 ref=next(r['ids'] for r in rows if r['name']=='fixed')
 for r in rows:
    f=[i for i,(a,b) in enumerate(zip(r['ids'],ref)) if a!=b]
    print(p,r['name'],round(r['tps'],3),sum(r['exit']),128-len(f),f[:1],len(set(r['ids'])))
for k in ('validation','test'):
 p=d[k]['positions']
 for name,cut in d['thresholds'].items():
    scores=p['cosine' if name=='stress' else name]
    print(k,name,sum(x>cut for x in scores),sum(x>cut and f for x,f in zip(scores,p['flip'])))
