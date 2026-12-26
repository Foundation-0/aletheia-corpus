import json,subprocess,sys
from pathlib import Path
from collections import Counter
def check(v):
    if not v:raise ValueError('snapshot invariant failed')
def read(f):return json.loads(Path(f+'.json').read_text())
d=read('LINK_DAG');n=d['nodes'];E=d['edges'];X=d['cross_references']
check((len(n),len(E),len(X))==(1329,1773,486))
check(all(n[e['source']]['depth']<n[e['target']]['depth'] for e in E))
check(all(n[e['source']]['depth']>=n[e['target']]['depth'] for e in X))
check({e['target'] for e in E}==set(n)-{d['root']})
check(len([e for e in E+X if e['relation']=='loc'])==72)
check(len([v for v in n.values() if v.get('pages')])==85)
check([len(d['inventory'][k]) for k in ['publications','patents','writing','public_work']]==[47,46,40,14])
r=read('REPOSITORIES');check(len(r)==17==read('AUTHOR_EVIDENCE')['sjmoran_public_repos'])
check(all(not v['private'] and not v['truncated'] and v['tree']==v['branches'][v['default']] for v in r.values()))
check(sum(b!='main' for v in r.values() for b in v['branches'])==79)
check(sum(len(v['branches'])-1 for v in r.values())==67)
check(Counter(p['base'] for v in r.values() for p in v['open_prs'])=={'master':5})
a=read('interpositions');check(set(a)==set('RBNGK'))
check(all(v['rag_available'] and len({p['pillar'] for p in v['pillar_matrix']})==7 for v in a.values()))
cols=['optimization_quantization','architecture_silicon','pure_math_formal','bio_connectome','physical_engineering','verification_swarm','historical_heritage']
s=Path('SJMORAN_PORTAL_DOSSIER.md').read_text()
for k,v in a.items():
    row=next(line for line in s.splitlines() if line.startswith('| '+k+' |'))
    scores={p['pillar']:p['score'] for p in v['pillar_matrix']}
    check([int(x.strip().split('/')[0]) for x in row.split('|')[2:-1]]==[scores[c] for c in cols])
for args in [[],['-O']]:
    check(subprocess.check_output([sys.executable,'-I','-B',*args,'exact_probes.py'])==Path('exact_results.json').read_bytes())
print('PASS graph reachability and DAG order, counts, default heads, PR bases, 35 matrix cells, arithmetic replays')
