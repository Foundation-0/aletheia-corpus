import sys, time; sys.path.insert(0,'.')
from fractions import Fraction as Fr
from core import FP
from ec import *
F=FP(128)
t0=time.time()
def q(E):
    tp=E.torsion_points(B=300); t=len(tp)+1
    C=1
    for c in E.tamagawa().values(): C*=c
    return F.div(E.omega(F)*C, F.fx(t*t)), t, C
seen=set(); hits=[]
for a1 in (0,1):
  for a2 in range(-6,7):
    for a4 in range(-40,41):
        ai=[a1,a2,0,a4,0]
        E=EC(ai)
        if E.disc==0: continue
        m=minimal_model(E.c4,E.c6)
        if tuple(m) in seen: continue
        seen.add(tuple(m))
        E=EC(m)
        if max(p for p,e in factor(E.disc))>3000: continue
        if not E.is_semistable_minimal(): continue
        if E.root_number()!=1: continue
        tp=E.torsion_points(B=300)
        two=[T for T in tp if E.add(T,T) is None]
        q1,t1,C1=q(E)
        for T in two:
            m2,raw=velu(E,[T]); E2=EC(m2)
            if not E2.is_semistable_minimal(): continue
            q2,t2,C2=q(E2)
            rat=F.div(q1,q2)
            # ratio should be rational square if rank 0
            r=Fr(rat,F.ONE).limit_denominator(64)
            if r!=1:
                hits.append((E.conductor(),m,m2,str(r),t1,C1,t2,C2))
hits.sort()
for h in hits[:40]: print(h)
print(len(hits), time.time()-t0)
