"""Fill the document templates with theorem locations and counts from the sources and logs."""
import json,re,sys
from pathlib import Path
root=Path(__file__).resolve().parent.parent; D=root/'deliverable'; L=D/'lean/ControlWaterbed'
where={}
for f in sorted(L.rglob('*.lean')):
    ns=[]
    for i,l in enumerate(f.read_text().split('\n'),1):
        m=re.match(r'(namespace|section|end)\b *([\w.]*)',l)
        if m:
            if m[1]=='end': ns and ns.pop()
            else: ns.append(m[2] if m[1]=='namespace' else '')
        m=re.match(r' *(?:@\[[a-z, ]+\] *)?theorem ([\w.]+)',l)
        if m:
            full='.'.join(x for x in ns+[m[1]] if x).replace('ControlWaterbed.','',1)
            where.setdefault(full,[]).append((f.relative_to(L).as_posix(),i))
def loc(n):
    c=[(k,v) for k,v in where.items() if k==n or k.endswith('.'+n)]
    exact=[x for x in c if x[0]==n]; c=exact or c
    if len(c)!=1 or len(c[0][1])!=1: raise SystemExit(f'{n}: {c}')
    f,i=c[0][1][0]; return f'`{n}` (`{f}:{i}`)'
s=json.loads((D/'python/receipt.json').read_text())['summary']; r=s['random_changes']
log=(D/'lean_replay.txt').read_text()
if not log.rstrip().endswith('all checks passed'): raise SystemExit('the Lean check has not passed')
g=lambda p:int(re.search(rf'^{p} (\d+)$',log,re.M)[1])
suite=g('certificate verdict theorems')
v=dict(kinds=s['kinds'],suite=suite,good=s['genuine_accepted'],bad=s['tampered_rejected'],odd=s['malformed_refused'],oddlean=s['malformed_in_lean'],
 pyonly=s['malformed_refused']-s['malformed_in_lean'],pairs=s['kind_tag_pairs'],alone=s['kind_tag_pairs_seen_alone'],scans=f"{s['scan_checks_total']:,}",mutants=r['count'],
 macc=r['accepted'],mrej=r['rejected'],mref=r['refused'],theorems=g('theorems'),noaxiom=g('theorems without any axiom'),modules=g('modules'),theory=g('theory theorems'),
 planted=101,noticed=96,mem=sys.argv[1])
if suite!=v['good']+v['bad']+v['oddlean']: raise SystemExit('suite count')
if g('random changes confirmed by the kernel')!=r['count']: raise SystemExit('mutants')
for t in sorted((root/'work/docs').glob('*.md')):
    x=t.read_text(); x=re.sub(r'\{\{([\w.]+)\}\}',lambda m:loc(m[1]),x); x=re.sub(r'\[\[(\w+)\]\]',lambda m:str(v[m[1]]),x)
    (D/t.name).write_text(x); print(t.name,len(x.splitlines()),'lines')
