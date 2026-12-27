"""n = 9: extreme values of D4/i on connected graphs. Run from the package directory: python3 -B r2/ex9_extremes.py"""
import sys; sys.path.insert(0,'.')
import verify_taletskii_k4_full as V
from fractions import Fraction as F
from multiprocessing import Pool
def ext(old):
    n=len(old)+1; top=max(x.bit_count() for x in old); out=set()
    for s in range(1<<(n-1)):
        z=s.bit_count()
        if z<top or any(s>>v&1 and old[v].bit_count()+1>z for v in range(n-1)): continue
        out.add(V.canonical(n,[old[v]|(s>>v&1)<<(n-1) for v in range(n-1)]+[s]))
    return out
def test(g):
    n=len(g);deg=sorted(x.bit_count() for x in g);s=sum(deg)-4*n;d,i=V.fast_DI(n,g)
    return V.is_conn(n,g),s,d,i,tuple(deg),V.phi2(d,i,s)>1,(s<=0 and d>i),not V.repaired(d,i,s)
if __name__=='__main__':
    lev=[(0,)]
    with Pool(12) as P:
        for n in range(2,10):
            f=set()
            for o in P.imap_unordered(ext,lev,64 if n>7 else 8): f|=o
            lev=sorted(f)
        r=P.map(test,lev,256)
    print('graphs',len(lev),'connected',sum(x[0] for x in r))
    print('connected Phi>1:',sum(x[0] and x[5] for x in r),' any D4>i at S<=0:',sum(x[6] for x in r),' connected repaired inequality fails:',sum(x[0] and x[7] for x in r))
    for name,sel in (('connected S=6',lambda x:x[1]==6),('connected nonregular S=0',lambda x:x[1]==0 and set(x[4])!={4})):
        b=sorted(((F(x[2],x[3]),)+x[2:5] for x in r if x[0] and sel(x)),reverse=True)
        print(name,len(b),'graphs; largest D4/i:',[(str(t[0]),)+t[1:] for t in b[:2]])
