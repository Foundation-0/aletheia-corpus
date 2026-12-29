"""H_X=[a|b], H_Z=[c|d] over Z_N: look for holonomy gaps with k>0 and distance >=3; record equivariant depth."""
import itertools,sys,random
from holo import *
N=int(sys.argv[1]); wa,wb,wc,wd=map(int,sys.argv[2:6]); lim=float(sys.argv[6]) if len(sys.argv)>6 else 50
import time; t0=time.time(); random.seed(1)
def rk(rows):
    piv={}
    for r in rows:
        while r:
            h=r.bit_length()
            if h in piv: r^=piv[h]
            else: piv[h]=r; break
    return piv
def inspan(p,r):
    while r:
        h=r.bit_length()
        if h not in p: return False
        r^=p[h]
    return True
def codepar(a,b,c,d):
    n=2*N
    hx=[sum(1<<((g+s)%N) for s in a)|sum(1<<(N+(g+t)%N) for t in b) for g in range(N)]
    hz=[sum(1<<((g+s)%N) for s in c)|sum(1<<(N+(g+t)%N) for t in d) for g in range(N)]
    px,pz=rk(hx),rk(hz); k=n-len(px)-len(pz)
    if k==0: return n,0,0
    for w in range(1,5):
        for S in itertools.combinations(range(n),w):
            v=sum(1<<i for i in S)
            for h,p in((hx,pz),(hz,px)):
                if all(bin(v&r).count('1')%2==0 for r in h) and not inspan(p,v): return n,k,w
    return n,k,5
sub=lambda w:[(0,)+c for c in itertools.combinations(range(1,N),w-1)]
al=lambda w:list(itertools.combinations(range(N),w))
E=edges((((0,)*wa,(0,)*wc),((0,)*wb,(0,)*wd))); P=paths(E); T=max(wa+wb,wc+wd,wa+wc,wb+wd)
bs=solve(E,T,list(P.values()),getmodel=False)[0]
cnt=0; best={}; g2=0; complete=True
if bs:
    for a in sub(wa):
        for c in sub(wc):
            for b in sub(wb):
                for d in al(wd):
                    if time.time()-t0>lim: complete=False; break
                    cn=[0]*N
                    for s in a:
                        for t in c: cn[(s-t)%N]^=1
                    for s in b:
                        for t in d: cn[(s-t)%N]^=1
                    if any(cn): continue
                    cnt+=1
                    volt=list(a)+list(c)+list(b)+list(d)
                    F=fibs(E,P,volt,lambda x,y:(x+y)%N,lambda x:-x%N)
                    if solve(E,T,F,getmodel=False)[0]: continue
                    q=codepar(a,b,c,d); g=1
                    while not solve(E,T+g,F,getmodel=False)[0]: g+=1
                    key=(q[1]>0,q[2],g)
                    if key not in best: best[key]=(q,a,b,c,d)
print(f'N={N} w=({wa},{wb};{wc},{wd}) T={T} base={bs} lifts={cnt} complete={complete} gaps(k>0,d,extra depth):',best,flush=True)
