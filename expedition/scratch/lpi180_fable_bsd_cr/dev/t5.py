import sys, time; sys.path.insert(0,'.')
from fractions import Fraction as Fr
from core import FP
from ec import *
F=FP(192)
def small_points(E2, xr=300, dr=8):
    pts=[]
    for xd in range(1,dr):
      for xn in range(-xr,xr):
        if gcd(xn,xd)!=1: continue
        x=Fr(xn,xd*xd)
        bb=E2.a1*x+E2.a3; D=bb*bb+4*(x**3+E2.a2*x*x+E2.a4*x+E2.a6)
        if D>=0:
            n_,d_=D.numerator,D.denominator
            if isqrt(n_)**2==n_ and isqrt(d_)**2==d_:
                pts.append((x,(-bb+Fr(isqrt(n_),isqrt(d_)))/2))
    return pts
def run(N,ai,r):
    E=EC(ai); tp=E.torsion_points(B=300); t=len(tp)+1
    tam=E.tamagawa(); C=1
    for c in tam.values(): C*=c
    pts=[p for p in small_points(E) if p not in tp]
    hs=sorted([(E.height(F,p),p) for p in pts],key=lambda z:z[0])
    print(N,ai,'t',t,tam,'npts',len(pts),[(F.dec(h,12),str(p[0]),str(p[1])) for h,p in hs[:8]])
    # greedy basis by minimal regulator
    basis=[hs[0][1]]
    if r==2:
        best=None
        for h,p in hs[1:40]:
            H=E.pairing_matrix(F,[basis[0],p]); d=det(F,H)
            if d>F.ONE>>20 and (best is None or d<best[0]): best=(d,p)
        basis.append(best[1])
    H=E.pairing_matrix(F,basis); R=det(F,H)
    L=E.lam(F,N,r,xmax=60); Om=E.omega(F)
    print('   basis',[(str(p[0]),str(p[1])) for p in basis],'Reg',F.dec(R,15),'Om',F.dec(Om,15),'Sha_an',F.dec(F.div(2*L[r]*t*t,F.mul(Om,R)*C),15))
    return E,basis,R,tp
E,b,R1,tp=run(65,[1,0,0,-1,0],1); m,raw=velu(E,subgroup(E,tp)); E2,b2,R2,_=run(65,m,1); print('Reg ratio',F.dec(F.div(R2,R1),15))
E,b,R1,tp=run(2454,[1,1,0,-6,0],2); m,raw=velu(E,subgroup(E,tp)); print(m); E2,b2,R2,_=run(2454,m,2); print('Reg ratio',F.dec(F.div(R2,R1),15))
