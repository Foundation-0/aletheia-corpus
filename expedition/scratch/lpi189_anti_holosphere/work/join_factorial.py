from pathlib import Path
import runpy
from fractions import Fraction as Q
import json
m=runpy.run_path(str(Path(__file__).with_name('verify_tooling_imprint_cancellation.py')))
s=m['load_real_structures'](Path('../..'))
graphs=[m['build_graph'](s,b) for b in [False,True]]
c=m['build_classifiers'](graphs[0])
terms={k:m['tokenize'](graphs[0]['nodes'][k]['text']) for k in c['tag']}
args=({k:frozenset(v) for k,v in terms.items()},{k:{t:v.count(t) for t in set(v)} for k,v in terms.items()},{k:len(v) for k,v in terms.items()})
hubs=set(m['HOLO_HUBS'])
print('shipped tags, enriched tags, content', sum(bool(set(i.get('operator_tags',()))&hubs) for i in s['web_index']['nodes']),sum(c['tag'].values()),sum(c['content'].values()))
print('raw holosphere hub present',any(x[0]=='holosphere' for x in s['operator_catalog']))
print('raw holosphere tag frequency',sum('holosphere' in i.get('operator_tags',()) for i in s['web_index']['nodes']))
print('catalog',[(x[0],x[4]) for x in s['operator_catalog'] if x[0] in hubs])
for label in ['NON_SPHERICAL_QUERIES','GEOMETRIC_QUERIES']:
    print(label)
    queries=m[label]
    original=None
    for i,variant in [(0,'unmodified'),(1,'unmodified'),(0,'cancelled'),(1,'cancelled')]:
        hits=[m['run_query'](graphs[i],q,variant,*args)['hits'] for q in queries]
        if any(len(h)!=12 or len(set(h))!=12 for h in hits): raise ValueError('short or duplicate ranking')
        if original is None: original=hits
        content=[sum(c['content'][k] for k in h) for h in hits]
        tag=sum(c['tag'][k] for h in hits for k in h)
        pairs=[len(set(h)&set(o)) for h,o in zip(hits,original)]
        print('strip',i,'rank',variant,'content',content,sum(content),'tags',tag,'retained',sum(pairs))
