exec(open('minors.py').read().split('best=37')[0])
def bits(s):return sum(1<<i for i in s)
def unpack(x):return [i for i in range(1270) if (x>>i)&1]
B=[bits(r) for r in Z]
base=[bits(s) for s in sups]
best=37
def beam(seed,width,depth):
 global best
 pool={x:(i,[]) for i,x in enumerate(seed)}
 done=set()
 for t in range(depth):
  trial={}
  for v,(i,ops) in pool.items():
   done.add(v)
   wt=v.bit_count()
   if wt<best:
    best=wt;print(wt,i,ops,unpack(v),flush=True)
   for j,r in enumerate(B):
    if (v&r).bit_count()>=2 and v^r not in done:
     trial[v^r]=(i,ops+[j])
  pool={x:trial[x] for x in sorted(trial,key=int.bit_count)[:width]}
beam(base,1500,20)
