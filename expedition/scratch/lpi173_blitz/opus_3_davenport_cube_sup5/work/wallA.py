import sys, itertools
from math import gcd
def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def kernel_basis(V):
    # V: list of n column vectors in Z^3; return integer basis of {a: sum a_i V_i = 0}
    n=len(V); rows=[[V[j][i] for j in range(n)] for i in range(3)]
    U=[[1 if i==j else 0 for j in range(n)] for i in range(n)]  # columns ops tracked: U[j] is column j as vector
    cols=[list(V[j]) for j in range(n)]; U=[[1 if i==j else 0 for i in range(n)] for j in range(n)]
    piv=0
    for r in range(3):
        # make cols[piv..] have zero in row r except one
        while True:
            nz=[j for j in range(piv,n) if cols[j][r]!=0]
            if len(nz)<=1: break
            j0=min(nz,key=lambda j:abs(cols[j][r]))
            for j in nz:
                if j!=j0:
                    q=cols[j][r]//cols[j0][r]
                    cols[j]=[x-q*y for x,y in zip(cols[j],cols[j0])]; U[j]=[x-q*y for x,y in zip(U[j],U[j0])]
        if nz:
            j0=nz[0]; cols[piv],cols[j0]=cols[j0],cols[piv]; U[piv],U[j0]=U[j0],U[piv]; piv+=1
    return [U[j] for j in range(piv,n)]
def hilbert_full(V):
    K=kernel_basis(V)
    if len(K)!=2: raise RuntimeError("rank")
    k1,k2=K; n=len(V)
    # extreme rays: directions (x,y) where some coord zero and others >=0
    cands=[]
    for i in range(n):
        x,y=k2[i],-k1[i]  # (x k1 + y k2)_i = x k1i + y k2i = k2i k1i - k1i k2i = 0
        g=gcd(x,y)
        if g==0: continue
        for s in (1,-1):
            X,Y=s*x//g,s*y//g
            vec=[X*a+Y*b for a,b in zip(k1,k2)]
            if all(v>=0 for v in vec) and any(v>0 for v in vec):
                cands.append((X,Y))
    cands=sorted(set(cands))
    if len(cands)!=2: return None
    (x1,y1),(x2,y2)=cands
    if x1*y2-y1*x2<0: (x1,y1),(x2,y2)=(x2,y2),(x1,y1)
    def egcd(a,b):
        if b==0: return (a,1,0)
        g,x,y=egcd(b,a%b); return (g,y,x-(a//b)*y)
    g,u,v=egcd(x1,y1)
    if g<0: u,v,g=-u,-v,-g
    if g!=1: raise RuntimeError("prim")
    p,q=-v,u
    if x1*q-y1*p!=1: raise RuntimeError("det")
    beta=x1*y2-y1*x2; alpha=x2*q-y2*p
    if [alpha*x1+beta*p, alpha*y1+beta*q]!=[x2,y2]: raise RuntimeError("solve")
    res=[]; best=None
    # points (x,y) = x r + y w', cone: y>=0, x>= alpha*y/beta
    minfrac=None
    for y in range(1,beta):
        x=-((-alpha*y)//beta)
        fr=x*beta-alpha*y
        if minfrac is None or fr<minfrac:
            minfrac=fr
            X=x*x1+y*p; Y=x*y1+y*q
            vec=[X*a+Y*b for a,b in zip(k1,k2)]
            if all(v>0 for v in vec): res.append(vec)
    return res
def chiral(m1,m2,m3):
    out=[]
    for sx,sy,sz in itertools.product((1,-1),repeat=3):
        out.append(((-sx*m1,sy*m2,-sz*m3),(sx*(m1-1),sy*m2,sz*m3),(sx*m1,-sy*(m2-1),-sz*m3),(-sx*m1,-sy*m2,sz*(m3-1))))
        out.append(((-sx*m1,sy*m2,-sz*m3),(sx*(m1-1),-sy*m2,-sz*m3),(-sx*m1,-sy*(m2-1),sz*m3),(sx*m1,sy*m2,sz*(m3-1))))
    return out
def attains(m1,m2,m3):
    return gcd(4*m2*m3-2*m3+1,4*m3*m1-2*m1+1)==1 or gcd(4*m2*m3-2*m2+1,4*m1*m2-2*m1+1)==1
def run(m1,m2,m3):
    C=8*m1*m2*m3+(2*m1-1)*(2*m2-1)*(2*m3-1)
    B=[(x,y,z) for x in range(-m1,m1+1) for y in range(-m2,m2+1) for z in range(-m3,m3+1) if (x,y,z)!=(0,0,0)]
    best=0; arg=None; hist={}
    for idx,T in enumerate(chiral(m1,m2,m3)[:2]):
        # check gcd
        for w in B:
            if w in T: continue
            H=hilbert_full(list(T)+[w])
            if not H: continue
            for a in H:
                L=sum(a); hist[C-L]=hist.get(C-L,0)+1
                if L>best: best=L; arg=(T,w,a)
    return C,best,arg,sorted(hist.items())[:6]
if __name__=="__main__":
    for m1 in range(2,6):
        for m2 in range(m1,7):
            for m3 in range(m2,8):
                if attains(m1,m2,m3):
                    C,b,arg,h=run(m1,m2,m3); print((m1,m2,m3),C,C-b,arg,h,flush=True)
