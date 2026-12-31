import sys,random
from multiprocessing import Pool
from math import comb
from ex6 import defic
from ex4 import *
from ex2 import Pok,surplus,split_best
def null_mod(M,n,p=P):
    piv=[];rows=[r[:] for r in M];r=0
    for c in range(n):
        i=next((i for i in range(r,len(rows)) if rows[i][c]%p),None)
        if i is None: continue
        rows[r],rows[i]=rows[i],rows[r]; iv=pow(rows[r][c],-1,p); rows[r]=[x*iv%p for x in rows[r]]
        for j in range(len(rows)):
            if j!=r and rows[j][c]: 
                f=rows[j][c]; rows[j]=[(x-f*y)%p for x,y in zip(rows[j],rows[r])]
        piv.append(c); r+=1
    out=[]
    for f in range(n):
        if f in piv: continue
        v=[0]*n; v[f]=1
        for i,c in enumerate(piv): v[c]=-rows[i][f]%p
        out.append(v)
    return out
class Span:
    def __init__(s): s.piv=[]
    def add(s,r):
        for c,q in s.piv:
            v=r[c]
            if v: r=[(x-v*y)%P for x,y in zip(r,q)]
        c=next((i for i,x in enumerate(r) if x),None)
        if c is None: return False
        iv=pow(r[c],-1,P); s.piv.append((c,[x*iv%P for x in r])); return True
def wedges(d,t,ph,ws,sp,cap):
    N=sum(t); lab=[i for i,n in enumerate(t) for _ in range(n)]
    M=[[ws[lab[v]][e]*ph[v][a]%P for v in range(N)] for e in (0,1) for a in range(d+1)]
    L=null_mod(M,N); E=[(u,v) for u in range(N) for v in range(u) if lab[u]!=lab[v]]
    for i in range(len(L)):
        for j in range(i):
            l,m=L[i],L[j]
            sp.add([ (ws[lab[u]][0]*ws[lab[v]][1]-ws[lab[u]][1]*ws[lab[v]][0])*(l[u]*m[v]-m[u]*l[v])%P for u,v in E])
            if len(sp.piv)>=cap: return
def job(a):
    d,t=a; rng=random.Random(repr(a)); N=sum(t); k=len(t)
    ph=[[rng.randrange(P) for _ in range(d)]+[1] for _ in range(N)]
    tot=surplus(d,t)+defic(d,t)
    s1=Span()
    for mask in range(1,1<<(k-1)):
        a_=sum(t[i] for i in range(k) if mask>>i&1)
        if a_>=d+2 and N-a_>=d+2: wedges(d,t,ph,[(1,0) if mask>>i&1 else (0,1) for i in range(k)],s1,tot+1)
    s2=Span()
    last=-1
    for it in range(12):
        ws=[(rng.randrange(1,P),rng.randrange(1,P)) for _ in range(k)]
        wedges(d,t,ph,ws,s2,tot+1)
        if len(s2.piv)==last or k==3: break
        last=len(s2.piv)
    return d,t,surplus(d,t),defic(d,t),tot,len(s1.piv),len(s2.piv)
if __name__=="__main__":
    J=[(d,t) for d in range(int(sys.argv[1]),int(sys.argv[2])+1) for t in sorted(viol(d)) if Pok(d,t) and sum(t)<=int(sys.argv[3])]
    with Pool(5) as p:
        for r in p.imap(job,J,chunksize=1): print(*r,"split" if r[5]>r[2] else "NOTsplit","" if r[6]==r[4] else "wedge<total", flush=True)
