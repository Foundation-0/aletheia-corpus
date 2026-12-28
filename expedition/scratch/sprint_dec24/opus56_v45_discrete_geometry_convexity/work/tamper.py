import json,re,shutil,subprocess,hashlib,sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
src=Path(sys.argv[1]); base=Path('/tmp/dgc_tamper'); shutil.rmtree(base,ignore_errors=True); base.mkdir()
def resum(r):
    fs=sorted(p.relative_to(r).as_posix() for p in r.rglob('*') if p.is_file() and p.name!='SHA256SUMS')
    (r/'SHA256SUMS').write_text("".join(f"{hashlib.sha256((r/f).read_bytes()).hexdigest()}  {f}\n" for f in fs))
def js(r,n,f):
    d=json.loads((r/n).read_text()); f(d); (r/n).write_text("[\n"+",\n".join("  "+json.dumps(x) for x in d)+"\n]\n")
def sub(r,n,a,b):
    t=(r/n).read_text(); assert a in t,(n,a); (r/n).write_text(t.replace(a,b,1))
def t_code(d): next(x for x in d if x['code'])['code']=0
def t_field(k,i,j):
    def f(d): next(x for x in d if x['kind']==k and x['code']==0)['fields'][i][j]+=1
    return f
def swap(r):
    L=(r/'lean_verdicts.txt').read_text().split('\n'); i=next(i for i in range(len(L)) if L[i]!=L[i+1]); L[i],L[i+1]=L[i+1],L[i]; (r/'lean_verdicts.txt').write_text('\n'.join(L))
P='DiscreteGeometryConvexity/Parity/Part0.lean'
T={ 'none (control)':(lambda r:None,0),
'fault code set to 0':(lambda r:js(r,'certificates.json',t_code),1),
'mutant removed':(lambda r:js(r,'mutants.json',lambda d:d.pop()),1),
'mutants reordered':(lambda r:js(r,'mutants.json',lambda d:d.reverse()),1),
'LP solution changed':(lambda r:js(r,'certificates.json',t_field(9,3,0)),1),
'Radon weight changed':(lambda r:js(r,'certificates.json',t_field(1,1,0)),1),
'Reeve volume changed':(lambda r:js(r,'certificates.json',t_field(13,0,3)),1),
'Pick interior count changed':(lambda r:js(r,'certificates.json',t_field(12,0,1)),1),
'kind changed':(lambda r:js(r,'mutants.json',lambda d:d[0].update(kind=d[0]['kind']%14+1)),1),
'Lean verdicts swapped':(swap,1),
'Lean parity row changed':(lambda r:sub(r,P,', 0),',', 12),'),1),
'Python elementary test weakened':(lambda r:sub(r,'src/verify_package.py','area in (1, -1)','area in (1, -1, 2, -2)'),1),
'Python hull test weakened':(lambda r:sub(r,'src/verify_package.py','turn(cycle[i - 1], cycle[i], p) >= 0','turn(cycle[i - 1], cycle[i], p) >= -2'),1),
'README edited, sums old':(lambda r:sub(r,'README.md','Lean 4','Lean 5'),2),
'extra file, sums old':(lambda r:(r/'extra.txt').write_text('x'),2),
'Lean source deleted, sums old':(lambda r:(r/'DiscreteGeometryConvexity/Pick.lean').unlink(),2),
'digest changed':(lambda r:sub(r,'SHA256SUMS',(r/'SHA256SUMS').read_text()[:1],'g'),2)}
def go(it):
    i,(n,(f,m))=it; r=base/str(i); shutil.copytree(src,r,ignore=shutil.ignore_patterns('.lake')); f(r)
    if m<2: resum(r)
    p=subprocess.run(['python3','-I','-B','src/verify_package.py'],cwd=r,capture_output=True,text=True)
    return n,m,p.returncode,(p.stderr.strip().split('\n')[-1])[:90]
with ThreadPoolExecutor(4) as e: R=list(e.map(go,enumerate(T.items())))
for x in R: print(x)
print('refused',sum(x[1]>0 and x[2]!=0 for x in R),'of',len(T)-1); shutil.rmtree(base)
