from check import *
import itertools
def cof(B,p):
 mask=(1<<p)-1
 def rot(v,x):
    x%=p
    return ((v<<x)&mask)^(v>>(p-x))
 from functools import cache
 @cache
 def det(J):
    if not J:return 1
    row=B[len(J)-1]
    v=0
    for i,j in enumerate(J):
        if j in row:v^=rot(det(J[:i]+J[i+1:]),-row[j])
    return v
 for J in itertools.combinations(range(16),7):
    ds=[det(J[:i]+J[i+1:]) for i,j in enumerate(J)]
    yield J,ds
def pairing(w,p,which,a,y):
 B,pi=make(w,p,which,a)
 best=1000
 for J,ds in cof(B,p):
    wt=sum(d.bit_count() for d in ds)
    if wt>=best or wt==0:continue
    x=[]
    for j,d in zip(J,ds):
        while d:
            e=(d&-d).bit_length()-1
            x.append((pi[j],e))
            d &= d-1
    if not {0,6}&{j for j,_ in x}:continue
    for u in range(31):
        z={j*p+(u-e)%p for j,e in x}
        if len(z&set(y))%2:
            best=wt
            print(wt,J,u,sorted(z))
            break
if __name__=='__main__':
 a=[59,66,299,330,333,176,395,96]
 p=403
 y=[31*i for i in range(13)]+[6*p+(31*i+31-176-2*96)%p for i in range(13)]
 pairing(8,p,0,a,y)
