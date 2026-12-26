import sys, time; sys.path.insert(0,'.')
from fractions import Fraction as Fr
from core import FP
from ec import *
F=FP(256)
def velu(E, kernel_pts):
    """kernel_pts: all nonzero points of a finite rational subgroup. returns coefficient list of E/F."""
    a1,a2,a3,a4,a6=E.ai
    seen=set(); v=Fr(0); w=Fr(0)
    for Q in kernel_pts:
        if Q in seen: continue
        nQ=E.neg(Q); seen.add(Q); seen.add(nQ)
        x,y=Q
        gx=3*x*x+2*a2*x+a4-a1*y
        gy=-2*y-a1*x-a3
        if nQ==Q:
            vq=gx; uq=gy*gy   # = 0
        else:
            vq=2*gx-a1*gy; uq=gy*gy
        v+=vq; w+=uq+x*vq
    out=[Fr(a1),Fr(a2),Fr(a3),a4-5*v,a6-(a1*a1+4*a2)*v-7*w]
    assert all(c.denominator==1 for c in out)
    return [int(c) for c in out]
def same_curve(E1,E2):
    # Q-isomorphic iff exists u: c4' = u^4 c4, c6' = u^6 c6
    c4,c6,d4,d6=E1.c4,E1.c6,E2.c4,E2.c6
    return c4**3*d6**2==d4**3*c6**2 and (c6*d6>0 or (c6==0 and d6==0)) and c4*d4>=0
def info(name,ai,r=0,pts=[]):
    E=EC(ai); N=E.conductor(); w=E.root_number(); tp=E.torsion_points(); t=len(tp)+1
    tam=E.tamagawa(); C=1
    for c in tam.values(): C*=c
    Om=E.omega(F)
    L=E.lam(F,N,r+2)
    R=det(F,E.pairing_matrix(F,pts)) if pts else F.ONE
    sha=F.div(2*L[r]*t*t, F.mul(Om,R)*C)
    print(name,ai,'disc',factor(E.disc),'N',N,'w',w,'ss',E.is_semistable_minimal(),'tam',tam,'t',t,E.torsion_upper(),'Om',F.dec(Om,20),'Reg',F.dec(R,20),'L',[F.dec(v,12) for v in L[:r+1]],'Sha_an',F.dec(sha,25))
    return E,tp
t0=time.time()
E3,tp=info('11a3',[0,-1,1,0,0]); v=velu(E3,tp); print(' velu ->',v)
E1,tp=info('11a1',v); v=velu(E1,tp); print(' velu ->',v)
E2,tp=info('11a2',v)
for nm,ai in [('37b1',[0,1,1,-23,-50]),('37b2',[0,1,1,-1873,-31833]),('37b3',[0,1,1,-3,1])]:
    E,tp=info(nm,ai)
    if tp: print(' velu ->',velu(E,tp))
info('571a1',[0,-1,1,-929,-10595])
E,tp=info('681b1',[1,1,0,-1154,-15345]); print(tp)
if tp: 
    v=velu(E,tp); print(' velu ->',v); 
P=(Fr(1),Fr(0))
E,tp=info('65a1',[1,0,0,-1,0],1,[P]); v=velu(E,tp); print(' velu ->',v, tp)
E2=EC(v)
# find small points on E2
pts=[]
for xn in range(-50,200):
  for xd in [1,2,3,4,5]:
    x=Fr(xn,xd*xd)
    bb=E2.a1*x+E2.a3; D=bb*bb+4*(x**3+E2.a2*x*x+E2.a4*x+E2.a6)
    if D>=0:
        n_,d_=D.numerator,D.denominator
        if isqrt(n_)**2==n_ and isqrt(d_)**2==d_:
            pts.append((x,(-bb+Fr(isqrt(n_),isqrt(d_)))/2))
print([ (str(p[0]),str(p[1])) for p in pts][:20])
hs=[(E2.height(F,p),p) for p in pts if E2.mul(2,p) is not None]
hs.sort(); print([(F.dec(h,20),str(p[0]),str(p[1])) for h,p in hs[:5]])
info('65a2',v,1,[hs[0][1]])
print(time.time()-t0)
