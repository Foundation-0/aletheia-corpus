import random,sys
from math import comb
P=(1<<61)-1
def D(x): return x*(x+1)//2 if x>0 else 0
def rank_mod(rows,p=P):
    piv={}
    r=0
    for row in rows:
        row=[x%p for x in row]
        n=len(row)
        for c in range(n):
            v=row[c]
            if v:
                q=piv.get(c)
                if q is None:
                    iv=pow(v,-1,p); piv[c]=[x*iv%p for x in row]; r+=1; break
                row=[(x-v*y)%p for x,y in zip(row,q)]
    return r
def primal_def(d,t,rng):
    N=sum(t); lab=[i for i,n in enumerate(t) for _ in range(n)]
    pt=[[rng.randrange(P) for _ in range(d)] for _ in range(N)]
    rows=[]
    for u in range(N):
        for v in range(u):
            if lab[u]!=lab[v]:
                r=[0]*(d*N)
                for a in range(d):
                    x=pt[u][a]-pt[v][a]; r[u*d+a]=x; r[v*d+a]=-x
                rows.append(r)
    return d*N-comb(d+1,2)-rank_mod(rows)
def formula(d,t):
    t=sorted(t,reverse=True); n1=t[0]; q=sum(t)-n1; p=q-d-1
    if n1<d+1 or p<0: return None
    return max(0,sum(max(0,D(n-p)-n) for n in t[1:])-n1)
def parts(N,mx,mn):
    if N==0: yield (); return
    for a in range(min(N,mx),mn-1,-1):
        for r in parts(N-a,a,mn): yield (a,)+r
if __name__=="__main__":
    rng=random.Random(5); cnt=0; bad=0; nz=0
    for d in range(2,6):
        for N in range(2*d+2,2*d+9 if d<5 else 2*d+7):
            for t in parts(N,N,1):
                f=formula(d,t)
                if f is None: continue
                g=primal_def(d,t,rng); cnt+=1; nz+=f>0
                if f!=g: bad+=1; print("BAD",d,t,f,g)
    print(cnt,nz,bad)
    for d,t in [(8,(10,6,4)),(9,(12,6,5)),(9,(13,6,5)),(9,(14,7,4)),(9,(15,7,4)),(9,(10,6,4,1)),(10,(15,7,5)),(11,(13,7,7)),(12,(21,8,6)),(12,(15,6,6,2)),(13,(17,7,4,4)),(16,(17,8,6,5)),(16,(20,9,5,5)),(17,(18,7,7,6)),(15,(17,7,4,4,2))]:
        print(d,t,formula(d,t),primal_def(d,t,rng),flush=True)
