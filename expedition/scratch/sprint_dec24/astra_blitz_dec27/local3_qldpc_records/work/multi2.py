import random,subprocess,json,itertools
exec(open('cut.py').read().split('for f in glob')[0])
random.seed(190)
for f in ['144-12-12','126-12-10','120-8-12','126-12-12']:
 n=int(f.split('-')[0])
 a,b=json.load(open(f+'.json')).values()
 x,z=[[list(map(int,l.split())) for l in t.splitlines()[1:]] for t in open(f+'.min').read().split('side ')[1:]]
 def allowed(h,log):
  blocked=[{i} for i in range(n)]
  for r in log:
   for i in r:blocked[i].update(r)
  best=[()]
  while best:
   opts=[]
   for prev in best:
    for i in range(prev[-1]+1 if prev else 0,n):
     if not blocked[i].isdisjoint(prev):continue
     s=prev+(i,)
     if rank([r for r in h if set(s).isdisjoint(r)])==rankh-len(s):opts.append(s)
   if not opts:return best
   print(f,len(opts[0]),len(opts),opts[:2],flush=True)
   best=opts
   if len(best)>3000:best=random.sample(best,3000)
 rankh=rank(a)
 A,B=allowed(a,z),allowed(b,x)
 for _ in range(60):
  X,Z=random.choice(A),random.choice(B)
  if not set(X).isdisjoint(Z):continue
  cols=[i for i in range(n) if i not in X+Z]
  u,v=[[[cols.index(i) for i in r if i in cols] for r in h if set(s).isdisjoint(r)] for h,s in [(a,X),(b,Z)]]
  code=f"{len(cols)} {len(u)} {len(v)} {max(map(len,u+v))}\n"+''.join(' '.join(map(str,[len(r)]+r))+'\n' for r in u+v)
  report=subprocess.check_output(['./certify'],input=code,text=True)
  target=int(f.split('-')[2])-1
  if report.count(f'limit {target} ')==2 and 'k '+f.split('-')[1]+' ' in report:
   print('success',X,Z,report,flush=True)
   open(f+'.in','w').write(code)
   break
