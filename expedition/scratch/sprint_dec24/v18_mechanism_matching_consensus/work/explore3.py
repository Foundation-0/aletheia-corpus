import importlib.util, itertools
from fractions import Fraction as F
sp=importlib.util.spec_from_file_location("ck","mechanism_consensus_cert_checker.py");CK=importlib.util.module_from_spec(sp);sp.loader.exec_module(CK)
perms=list(itertools.permutations(range(3)))
# minimal voter counts for tie-free manipulation by like-minded group, by rule and group size
for rule in ("plurality","borda","runoff"):
    done=set()
    for n in range(1,14):
        hits={}
        for cnt in itertools.product(range(n+1),repeat=5):
            if sum(cnt)>n: continue
            cnt=cnt+(n-sum(cnt),)
            P=[p for p,c in zip(perms,cnt) for _ in range(c)]
            h=CK.outcome(rule,P,3)
            if h is None: continue
            for ti,t in enumerate(perms):
                for g in range(1,cnt[ti]+1):
                    if g in done: break
                    for l in perms:
                        if l==t: continue
                        start=sum(cnt[:ti])
                        Q=P[:start]+[l]*g+P[start+g:]
                        w=CK.outcome(rule,Q,3)
                        if w is not None and t.index(w)<t.index(h) and g not in hits:
                            hits[g]=(n,P,g,t,l,h,w)
        for g,v in sorted(hits.items()): print(rule,v)
        done|=set(hits)
        if 1 in done or len(done)>=3: break
# borda reversal
for n in (1,2,3):
  k=None
  for P in itertools.product(perms,repeat=n):
    for Q in itertools.product(perms,repeat=n):
      if all((p.index(0)<p.index(1))==(q.index(0)<q.index(1)) for p,q in zip(P,Q)) and CK.borda_points(P,3,0)>CK.borda_points(P,3,1) and CK.borda_points(Q,3,0)<CK.borda_points(Q,3,1):
        k=(P,Q);break
    if k:break
  print("reversal",n,k)
# receiver with complete 3x3 lists
def rec():
  import random
  for left in itertools.product(perms,repeat=3):
    for right in itertools.product(perms,repeat=3):
      m=CK.partners(left,right)
      for r in range(3):
        h=m.index(r)
        for l in perms:
          R=list(right);R[r]=l
          m2=CK.partners(left,R); g=m2.index(r)
          if right[r].index(g)<right[r].index(h):
            return left,right,r,l,h,g,m,m2
print(rec())
# most rounds for 3x3, 4x4
import random
mx=0
for left in itertools.product(perms,repeat=3):
  for right in itertools.product(perms,repeat=3):
    s=len(CK.deferred(left,right))-1
    if s>mx: mx=s; b=(left,right,CK.partners(left,right))
print(mx,b)
p4=list(itertools.permutations(range(4)));random.seed(3);mx=0
for _ in range(60000):
  left=[random.choice(p4) for _ in range(4)];right=[random.choice(p4) for _ in range(4)]
  s=len(CK.deferred(left,right))-1
  if s>mx: mx=s;b=(left,right,CK.partners(left,right));print(mx,b)
