from fractions import Fraction as F
from collections import Counter
pc=int.bit_count
def cert(m,pos,maxw,kmax,ks,lams):
    """data wires m (incl strobe at pos if not None)"""
    full=(1<<m)-1; sb=0 if pos is None else 1<<pos
    wl=[pc((x^(x>>1))&(full>>1)) for x in range(1<<m)]
    masks=[x for x in range(1<<m) if x&sb==sb and pc(x&~sb)<=maxw]
    worst={(k,l):0 for k in ks for l in lams}
    for u in range(1<<m):
        if u&sb or (pos is None and u>>(m-1)): continue
        h=Counter()
        for x in masks:
            P=x&~u;N=x&u
            same=(P&P>>1)|(N&N>>1);opp=(P&N>>1)|(N&P>>1)
            if kmax==2 and ((opp&~(same<<1))|((opp<<1)&~same))&full: continue
            w=pc(x);h[w,2*w-2*pc(same)+2*pc(opp),wl[u^x]-wl[u]]+=1
        for (k,l) in worst:
            left=256;t=0
            for c,n in sorted((16*(w+l*b)+k*l*d,n) for (w,b,d),n in h.items()):
                n=min(n,left);t+=n*c;left-=n
                if not left:break
            if left: raise SystemExit('few')
            worst[k,l]=max(worst[k,l],t)
    return {q:F(v,4096) for q,v in worst.items()}
import time
a=time.time();r=cert(11,5,10,4,(3,4,5,6),(0,1,2,4,5));print({q:(str(v),round(float(v),3)) for q,v in r.items()},time.time()-a)
a=time.time();r=cert(12,None,4,2,(3,4,5),(0,1,2,4,5));print({q:round(float(v+1+2*q[1]),3) for q,v in r.items()},time.time()-a)
