import sys, time; sys.path.insert(0,'.')
from fractions import Fraction as Fr
from core import FP
from ec import *
F=FP(256)
def pt(x,y): return (Fr(x),Fr(y))
t0=time.time()
for name, ai, pts, r in [('37a1',[0,0,1,-1,0],[pt(0,0)],1), ('389a1',[0,1,1,-2,0],[pt(-1,1),pt(0,0)],2), ('5077a1',[0,0,1,-7,6],[pt(-2,3),pt(-1,3),pt(0,2)],3),
                         ('11a1',[0,-1,1,-10,-20],[],0),('11a2',[0,-1,1,-7820,-263580],[],0),('11a3',[0,-1,1,0,0],[],0)]:
    E=EC(ai); N=E.conductor(); w=E.root_number()
    print(name, 'disc',E.disc,'N',N,'w',w,'semistable',E.is_semistable_minimal(),'tam',E.tamagawa(), 'tors', len(E.torsion_points())+1, E.torsion_upper(), [E.on_curve(P) for P in pts])
    Om=E.omega(F); print('  Omega',F.dec(Om,30))
    H=E.pairing_matrix(F,pts); R=det(F,H); print('  Reg',F.dec(R,30))
    L=E.lam(F,N,r+2); print('  Lam',[F.dec(v,35) for v in L])
    cr=2*L[r]; 
    C=1
    for c in E.tamagawa().values(): C*=c
    t=len(E.torsion_points())+1
    print('  c_r',F.dec(cr,30),' ratio Sha_an', F.dec(F.div(cr*t*t, F.mul(Om,R)*C),35), ' Z2', F.dec(F.div(2*L[r+2],L[r]),20), time.time()-t0)
