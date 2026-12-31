import json,time,random,sys
from math import comb,gcd
from multiprocessing import Pool
def primalQ(d,t,seed=1,B=3):
    rng=random.Random(seed);N=sum(t);lab=[i for i,n in enumerate(t) for _ in range(n)]
    pt=[[rng.randint(-B,B) for _ in range(d)] for _ in range(N)]
    piv={};r=0
    for u in range(N):
        for v in range(u):
            if lab[u]==lab[v]: continue
            row={}
            for a in range(d):
                x=pt[u][a]-pt[v][a]
                if x: row[u*d+a]=x; row[v*d+a]=-x
            while row:
                c=max(row); p=piv.get(c); f=row[c]
                if p is None: piv[c]=row; r+=1; break
                h=p[c]; g=gcd(f,h); f//=g; h//=g
                new={k:x*h for k,x in row.items()}
                for k,x in p.items():
                    y=new.get(k,0)-f*x
                    if y: new[k]=y
                    else: new.pop(k,None)
                g=0
                for x in new.values():
                    g=gcd(g,x)
                    if g==1: break
                row={k:x//g for k,x in new.items()} if g>1 else new
    return r
def J(a):
    s=time.time(); d,t=a; r=primalQ(d,t); return d,t,r-(d*sum(t)-comb(d+1,2)),round(time.time()-s,1)
if __name__=="__main__":
    D=json.load(open("OPUS62_DATA.json"))["dims"]
    L=[(8,D["8"]["exceptions"][0]),(10,[x for x in D["10"]["exceptions"] if x[0]==[11,7,6]][0])]
    for d in (11,12,13): 
        E=sorted(D[str(d)]["exceptions"],key=lambda x:sum(x[0])); L+=[(d,E[0]),(d,E[len(E)//2]),(d,E[-1])]
    with Pool(6) as p:
        for r in p.imap_unordered(J,[(d,tuple(e[0])) for d,e in L]): print(r,flush=True)
        print(J.__name__)
