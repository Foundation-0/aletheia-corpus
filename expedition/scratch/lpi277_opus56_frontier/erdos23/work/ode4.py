from math import sqrt
from fit import cond
import sys
LM=float(sys.argv[1]) if len(sys.argv)>1 else .25
def feas(x,F,k):
    # V1, II linear in lam: intersect intervals exactly
    lo,hi=0,LM
    a0=cond(x,F,k,0);a1=cond(x,F,k,1)
    for i in (0,1):
        c=a0[i];m=a1[i]-c
        if abs(m)<1e-15:
            if c>1e-13: return None
        elif m>0: hi=min(hi,-c/m)
        else: lo=max(lo,-c/m)
    return (lo,hi) if lo<=hi+1e-13 else None
def allok(x,F,k): return all(feas(x,F+(x/4-F)*(j/12)**2,k) for j in range(13))
def kmin(x,F):
    if allok(x,F,0): return 0
    if not allok(x,F,3): return None
    a,b=0,3
    for _ in range(22):
        c=(a+b)/2
        if allok(x,F,c): b=c
        else: a=c
    return b
if __name__=="__main__":
    x=2/7;F=1/49+1e-9;h=.0001;i=0
    while x<.5:
        k=kmin(x,F); s=sqrt(2*x*x-x/2); g=(x-s)**2
        if i%50==0 or k is None: print('%.4f g=%.6f gamma=%.6f k=%s lam=%s'%(x,F,g,k,feas(x,F,k) if k is not None else None))
        if k is None: break
        F-=k*h;x+=h;i+=1
    for x in [.29,.295,.30,.305,.31,.315,.32,.33,.34,.36,.4,.45]:
        a,b=0,x/4
        for _ in range(30):
            c=(a+b)/2
            if allok(x,c,0): b=c
            else:a=c
        print('F0',x,b)
