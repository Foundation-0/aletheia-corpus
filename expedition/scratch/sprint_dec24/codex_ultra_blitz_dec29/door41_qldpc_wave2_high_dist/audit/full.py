"""Rebuild every class using the pinned verifier and inventory all CSS memories."""
from pathlib import Path
import sys,csv,json,stim,collections,hashlib,subprocess
base=Path(__file__).resolve().parent.parent
D=base/'audit/final'
ref=(D/'head.txt').read_text().strip()
root=base/('.combined-'+ref[:12])
sys.path.insert(0,str(base/'official/verify'))
import check_frontier as F
files=[]
diff=[]
def read(name):
    with open(D/name) as f:
        return list(csv.DictReader(f))
board=read('board.csv')
pending=read('pending.csv')
staged=(base/'selection.txt').read_text().split()
for s in staged: files.append((root/'codes'/(s+'.json'),'staged',None))
for e in board+pending:
    name=e['slug']+'.json'
    path=D/e['source']/name if e['source'].startswith('pr-') else root/'codes'/name
    files.append((path,e['source'],e))
if {p.stem for p in (root/'codes').glob('*.json')}!=set(staged)|{e['slug'] for e in board}:
    raise ValueError('incomplete census')
def counts(c):
    nticks=0
    cx=set()
    pairs=0
    for op in c.flattened():
        if op.name=='TICK': nticks+=1
        elif op.name=='CX':
            cx.add(nticks)
            pairs+=len(op.targets_copy())//2
    return [c.num_qubits,len(cx),pairs]
allrows=[]
with open(D/'metrics.csv','w') as f,open(D/'memories.csv','w') as g:
    out=csv.writer(f)
    mem=csv.writer(g)
    out.writerow('source slug type n k d w class d_circ document_sha256'.split())
    mem.writerow('source slug type side rounds declared_distance physical cx_ticks total_cx'.split())
    for path,src,prior in files:
        raw=path.read_bytes()
        a=json.loads(raw)
        r=F.row_of(a,path.stem)
        r['level']=['local-2d-single','local-2d-bilayer','unrestricted'].index(r['locality_class'])
        r['source']=src
        allrows.append(r)
        label=['single','bilayer','unrestricted'][r['level']]
        row=[src,path.stem,r['code_type'],r['n'],r['k'],r['d'],r['w'],label,r['d_circ'] or '']
        if prior and list(map(str,row))!=[prior[k] for k in 'source slug type n k d w class d_circ'.split()]:
            diff.append([prior,row])
        out.writerow(row+[hashlib.sha256(raw).hexdigest()])
        if a.get('circuit') and not src.startswith('pr-'):
            for side,v in a['circuit']['d_circ'].items():
                p=root/'circuits'/path.stem/('memory_'+side.lower()+'.stim')
                mem.writerow([src,path.stem,r['code_type'],side,a['circuit']['rounds'],v['value']]+counts(stim.Circuit.from_file(p)))
(D/'metrics-diff.json').write_text(json.dumps(diff,indent=1)+'\n')
print('official metric discrepancies',len(diff),flush=True)
extras={}
for c in allrows[:len(staged)]:
    n,k,d,w=[c[a] for a in ('n','k','d','w')]
    prior=[a for a in allrows if a!=c and a['n']<=n and a['w']<=w]
    css=[a for a in prior if a['code_type']=='CSS']
    def best(arr,ty):
        cap=[0]
        for j in range(1,n+1):
            cap.append(max([cap[-1]]+[a['k']+cap[j-a['n']] for a in arr if a['n']<=j and (a[ty] or 0)>=d]))
        return cap[-1]
    vals={}
    for name,rows in [('all_css',css),('cell',[a for a in css if a['level']<=c['level']]),('any_type',prior)]:
        vals[name]={}
        for key in ('d','d_circ'):
            vals[name][key]=dict(pack=best(rows,key),blockers=[a['slug'] for a in rows if (a[key] or 0)>=d and a['k']>=k])
    vals['same_n_d_w']=[a['slug'] for a in css if a['n']==n and a['d']==d and a['w']==w]
    vals['same_n_k_any_type']=[a['slug'] for a in allrows if a!=c and a['n']==n and a['k']==k]
    extras[c['slug']]=vals
    print(c['slug'],[(a,vals[a]['d']['pack'],vals[a]['d_circ']['pack']) for a in ('all_css','cell','any_type')],flush=True)
(D/'pack.json').write_text(json.dumps(extras,indent=1)+'\n')
if diff: raise ValueError('review differences')
