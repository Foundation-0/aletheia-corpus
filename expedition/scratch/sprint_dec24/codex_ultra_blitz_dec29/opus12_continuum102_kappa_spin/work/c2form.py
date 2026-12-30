import sys
from fractions import Fraction as F
from asym import coeffs
from closed_forms import split
P=2**61-1
def rows(js,is_,n,comp):
    out=[]; k=0
    import random; rng=random.Random(5)
    for s in range(400):
        for t in range(1):
            rho=F(rng.randrange(1,997),997); A=rho*rho+F(rng.randrange(1,991),991)
            if rho>=1: continue
            v=split(coeffs(rho,A-rho*rho)[2],rho,A-rho*rho)[comp]
            m=lambda x: x.numerator%P*pow(x.denominator%P,-1,P)%P
            r,a=m(rho),m(A); out.append([pow(r,i,P)*pow(a,j,P)%P for i in is_ for j in js]+[m(v)]); k+=1
            if k==n: return out
def fit(is_,js,comp):
    keys=[(i,j) for i in is_ for j in js]; n=len(keys); M=rows(js,is_,n+15,comp); r=0; piv=[]
    for c in range(n):
        p=next((x for x in range(r,len(M)) if M[x][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; iv=pow(M[r][c],-1,P); M[r]=[x*iv%P for x in M[r]]
        for x in range(len(M)):
            if x!=r and M[x][c]:
                f=M[x][c]; M[x]=[(u-f*v)%P for u,v in zip(M[x],M[r])]
        piv.append(c); r+=1
    if any(row[-1] for row in M[r:]): return None
    def rat(x):
        for q in (1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,3*1024,3*4096,5*1024,5*4096,15*4096,3*16384,15*16384,105*4096):
            y=x*q%P; y=y-P if y>P//2 else y
            if abs(y)<10**7: return F(y,q)
        return "?%d"%x
    return {keys[c]:rat(M[k][-1]) for k,c in enumerate(piv) if M[k][-1]}
comp=int(sys.argv[1]); r=fit(range(-8,5),range(-4,5),comp); print(comp,r and {k:str(v) for k,v in r.items()})
