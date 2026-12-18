import sys
from collections import Counter
def load(fn):
    L=open(fn).read().split('\n'); t=int(L[0]); rows=[tuple(map(int,l.split())) for l in L[1:] if l.strip()]
    return t,rows
def labels(t,rows):
    lab=[]
    for x in range(1,t+1):
        u=1; deep=[]
        for p,b,q in rows:
            m=x+b; v=0
            while m%p==0 and p**(v+1)<=q: 
                m//=p; v+=1
            K=len(str(q))  # unused
            # deep if q | x+b
            if (x+b)%q==0: deep.append(p)
            u*=p**v
        lab.append((u,tuple(deep)))
    return lab
t,rows=load(sys.argv[1]); lab=labels(t,rows)
C=Counter(lab); F=len(C)
print("t",t,"F",F)
mult=Counter(C.values()); print("multiplicity histogram", sorted(mult.items()))
sing=[l for l,c in C.items() if c==1]
print("singletons",len(sing),"deep singletons",sum(1 for l in sing if l[1]))
big=[(l[0],c) for l,c in C.items() if c>1]; big.sort()
print("repeated labels (u:count):", big[:80])
import math
print("positions with label<=t/10:",sum(c for l,c in C.items() if l[0]<=t/10 and not l[1]))
print("labels of singletons (log_t):", sorted(round(math.log(l[0])/math.log(t),2) for l in sing)[:200])
