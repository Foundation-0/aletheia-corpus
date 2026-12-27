import sys; sys.path.insert(0,'.')
from yosys_verify_zeroskip import *
from collections import Counter
src=read_rtl()
for top in DI:
    nl,an=synth(top,src)
    loc=local_view(nl,an)
    R=Random(5)
    def cost(n,ops):
        v,null=settle(n,ops); 
        c=Counter()
        for t,ins,y in n['cells']: c[t]+=v[y].bit_count()
        inp=sum(v[b].bit_count() for p,(d,bits) in n['ports'].items() if d=='input' for b in bits)
        return 2*sum(c.values())/len(ops), 2*inp/len(ops), {k:round(2*x/len(ops),1) for k,x in c.items()}
    nz=lambda m:R.randrange(1,m)
    N=2000
    sets={'Z':[(0,0,5,0)]*4,'N':[(nz(16),nz(16),R.randrange(65536),1) for _ in range(N)],
      'W':[(a,b,R.randrange(65536),2) for a,b in ((nz(256),nz(256)) for _ in range(N))]}
    print(top,len(loc['cells']),Counter(c[0] for c in loc['cells']))
    for k,o in sets.items(): print(' local',k,cost(loc,o))
    for ch in (1,4,8,16,99):
      for pr in (True,):
        p=protect(nl,an,ch,prune=pr)
        print(ch,pr,len(p['cells']),depth_of(p),{k:cost(p,o) for k,o in sets.items()})
