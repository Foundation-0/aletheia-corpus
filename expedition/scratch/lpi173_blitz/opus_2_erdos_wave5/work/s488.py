import itertools, sys
from fractions import Fraction
N=int(sys.argv[1]); M=int(sys.argv[2])
best=(0,None)
for r in range(1,N):
  for A in itertools.combinations(range(2,N+1),r):
    # primitive only
    if any(b%a==0 for a in A for b in A if a<b): continue
    mx=A[-1]
    inB=[False]*(M+1)
    for a in A:
        for x in range(a,M+1,a): inB[x]=True
    cnt=[0]*(M+1)
    for x in range(1,M+1): cnt[x]=cnt[x-1]+inB[x]
    # ratio max over m>n>=mx of (cnt[m]/m)/(cnt[n]/n) ; = max_m dens(m) / min_{n<m} dens(n)
    mind=None; 
    for x in range(mx,M+1):
        d=Fraction(cnt[x],x)
        if mind is not None and d/mind>best[0]: best=(d/mind,(A,x,mindn))
        if mind is None or d<mind: mind=d; mindn=x
print(best, float(best[0]))
