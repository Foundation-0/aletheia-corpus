import sys, time; sys.path.insert(0,'.')
from fractions import Fraction as Fr
from core import FP
from ec import *
F=FP(256)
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
def small_points(E2, xr=200, dr=6):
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
t0=time.time()
E,tp=info('681b1',[1,1,0,-1154,-15345]); 
seen=[E.ai]
for T in tp:
    m,raw=velu(E,[T]); print(' velu by',T,'->',m)
    E2,tp2=info(' 681b?',m)
    for T2 in tp2:
        m2,raw=velu(E2,[T2]); print('    velu2 ->',m2)
        if tuple(m2) not in seen and m2!=m:
            seen.append(tuple(m2)); 
for m in seen[1:]: info('   681b??',list(m))
E,tp=info('65a1',[1,0,0,-1,0],1,[(Fr(1),Fr(0))]); m,raw=velu(E,tp); print(' velu ->',m, tp)
E2=EC(m)
pts=small_points(E2)
hs=sorted([(E2.height(F,p),p) for p in pts if E2.mul(2,p) is not None and E2.mul(4,p) is not None],key=lambda t:t[0]); print([(F.dec(h,20),str(p[0]),str(p[1])) for h,p in hs[:5]])
info('65a2',m,1,[hs[0][1]])
print(time.time()-t0)
