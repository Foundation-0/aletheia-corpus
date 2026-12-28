exec(open('multi.py').read().split('for f in [')[0])
from collections import Counter
f='124-10-12'
n=124
a,b=json.load(open(f+'.json')).values()
x,z=[[list(map(int,l.split())) for l in t.splitlines()[1:]] for t in open(f+'.min').read().split('side ')[1:]]
def opt(h,log):
  bad=set(p for r in log for p in itertools.combinations(r,3))
  cand=set()
  for r in h:
   for p,q in itertools.combinations(r,2):
    for i in range(n):
     if i not in (p,q):
      v=tuple(sorted([i,p,q]))
      if v not in bad:cand.add(v)
  print(len(cand),flush=True)
  cand=sorted(cand)
  random.shuffle(cand)
  return [t for t in cand[:3000] if rank([r for r in h if set(t).isdisjoint(r)])==54]
A,B=opt(a,z),opt(b,x)
print(len(A),len(B))
for _ in range(80):
 X,Z=random.choice(A),random.choice(B)
 if not set(X).isdisjoint(Z):continue
 cols=[i for i in range(n) if i not in X+Z]
 u,v=[[[cols.index(i) for i in r if i in cols] for r in h if set(s).isdisjoint(r)] for h,s in [(a,X),(b,Z)]]
 code=f"{len(cols)} {len(u)} {len(v)} {max(map(len,u+v))}\n"+''.join(' '.join(map(str,[len(r)]+r))+'\n' for r in u+v)
 report=subprocess.check_output(['./certify'],input=code,text=True)
 if report.count(f'limit 10 ')==2 and 'k 10 ' in report:
  print('success',X,Z,report,flush=True)
  open(f+'.in','w').write(code)
  break
