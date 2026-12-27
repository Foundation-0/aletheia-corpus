import sys; sys.path.insert(0,'.')
import verify_taletskii_k4_full as V
from multiprocessing import Pool
def ext(old):
    n=len(old)+1; top=max(x.bit_count() for x in old); out=set()
    for s in range(1<<(n-1)):
        z=s.bit_count()
        if z<top or any(s>>v&1 and old[v].bit_count()+1>z for v in range(n-1)): continue
        out.add(V.canonical(n,[old[v]|(s>>v&1)<<(n-1) for v in range(n-1)]+[s]))
    return out
def test(g):
    n=len(g);deg=[x.bit_count() for x in g];s=sum(deg)-4*n;d,i=V.fast_DI(n,g);c=V.is_conn(n,g);p=V.phi2(d,i,s)
    return c,s<=0,max(deg)>=7,(c and p>1),(s<=0 and d>i),(c and not V.repaired(d,i,s)),(d==i and s<=0 and set(deg)!={4})
if __name__=='__main__':
    lev=[(0,)]
    with Pool(12) as P:
        for n in range(2,10):
            f=set()
            for o in P.imap_unordered(ext,lev,64 if n>7 else 8): f|=o
            lev=sorted(f)
        r=P.map(test,lev,256)
    print('n=9 graphs',len(lev),'connected',sum(x[0] for x in r),'S<=0',sum(x[1] for x in r),'conn maxdeg>=7',sum(x[0] and x[2] for x in r))
    for j,nm in ((3,'connected Phi>1'),(4,'S<=0 and D4>i'),(5,'connected repaired fails'),(6,'equality off 4-regular')): print(nm,[lev[k] for k,x in enumerate(r) if x[j]])
