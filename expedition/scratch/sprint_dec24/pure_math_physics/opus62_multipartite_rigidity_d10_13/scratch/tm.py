import json,time,random,sys
from math import comb,gcd
D=json.load(open("OPUS62_DATA.json"))["dims"]
def primal(d,t,q,seed=1):
    rng=random.Random(seed);N=sum(t);lab=[i for i,n in enumerate(t) for _ in range(n)]
    pt=[[rng.randrange(q) for _ in range(d)] for _ in range(N)]
    # leading-column sparse elimination, vertices in order
    piv={};r=0
    for u in range(N):
        for v in range(u):
            if lab[u]==lab[v]: continue
            row={}
            for a in range(d):
                x=(pt[u][a]-pt[v][a])%q
                row[u*d+a]=x; row[v*d+a]=q-x
            # eliminate by largest column first
            while row:
                c=max(row); p=piv.get(c); f=row[c]
                if p is None:
                    iv=pow(f,-1,q); piv[c]={k:x*iv%q for k,x in row.items() if k!=c}; r+=1; break
                del row[c]
                for k,x in p.items():
                    y=(row.get(k,0)-f*x)%q
                    if y: row[k]=y
                    else: row.pop(k,None)
    return r
for d,t in [(10,(11,7,6)),(13,(7,7,7,2,2)),(13,(34,11,5)),(16,(8,8,8,4,2))]:
    s=time.time(); r=primal(d,t,(1<<31)-1); print(d,t,r-(d*sum(t)-comb(d+1,2)),"%.1f"%(time.time()-s),flush=True)
