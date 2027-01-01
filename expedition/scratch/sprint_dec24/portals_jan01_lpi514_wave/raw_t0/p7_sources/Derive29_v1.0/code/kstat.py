"""K + 1/2 = W^T W with W = 2 x 3 (rank two): a = first row, b = second row, b1 = 0.  Which simple statements hold, and which of them fix the step?"""
import numpy as np, math
from scipy.optimize import fsolve
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): exec(open('/tmp/v546/s/zero.py').read().split("if __name__")[0])
K=Kmat(r0,K11,K33,b); P=K+.5*np.eye(3)
a3=math.sqrt(P[2,2]-.5); print('r0',r0)
b3=math.sqrt(.5); a1=P[0,2]/a3; a2=P[0,1]/a1; b2=(P[1,2]-a2*a3)/b3
print('a',a1,a2,a3,'b2',b2,'check',a1*a1-P[0,0],a2*a2+b2*b2-P[1,1])
print('P11/K33 = %.4f against r+1 = %.4f ; b - (21/4) s/(s^2+1) = %.5f'%(P[0,0]/K33,r0+1,b-5.25*math.sqrt(r0+1)/(r0+2)))
# family of K with: K22=r+3/2, K12:K13=r:2, minor (K11+1/2)K33=K13^2, trace 21/4, tan^2 phi=1/(r+1); then K23 from rank two
def fam(r):
    c2=(r+1)/(r+2); a1=math.sqrt(5.25*c2); a3=math.sqrt(5.25*(1-c2)); a2=r*a3/2; b2=math.sqrt(r+2-a2*a2); return a1,a2,a3,b2
def Kf(r,sg=1): a1,a2,a3,b2=fam(r); a=np.array([a1,a2,a3]); bb=np.array([0,sg*b2,math.sqrt(.5)]); return np.outer(a,a)+np.outer(bb,bb)-.5*np.eye(3)
for r in(9.5,9.7,9.786,9.8,10): 
    Q=Kf(r); w,U=np.linalg.eigh(Q); print('r %.3f'%r,'K23/K13 %.4f'%(Q[1,2]/Q[0,2]),'60deg: u1^2 = %.4f'%U[0,0]**2,np.round(Q[np.triu_indices(3)],4))
from scipy.optimize import brentq
print('K23 = 2 K13 at r =',brentq(lambda r:Kf(r)[1,2]-2*Kf(r)[0,2],9,10.5)); print('60 degrees at r =',brentq(lambda r:np.linalg.eigh(Kf(r))[1][0,0]**2-.25,9,10.5))
E,F,G=EFG(r0); print('E/2r %.4f  F/8r %.4f  G/F*3/4 %.4f'%(E/2/r0,F/8/r0,.75*G/F))
