from lift import *
import collections
c,t,p=read('144-12-12')
for side in 'XZ':
 C,pair,T=sector(c,t,p,side)
 opts,zero=options(c,t,side,C,pair,T)
 F,stat=run(C,10,0)
 print(side,stat,flush=True)
 hist=collections.Counter()
 for path in F:
  v=lift(path,opts,zero,10-len(path))
  if v:hist[tuple(sorted(collections.Counter(j//72 for j in path).items()))]+=1
 print(hist,flush=True)
