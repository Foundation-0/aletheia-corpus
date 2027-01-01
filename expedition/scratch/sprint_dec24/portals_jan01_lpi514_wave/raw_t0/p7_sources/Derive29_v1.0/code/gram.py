"""K + 1/2 as a Gram matrix: three families = three vectors of a plane.  Which near-identities hold, which sets of statements fix the step."""
from model import *
from scipy.optimize import fsolve
def W_of(K):
    P=K+.5*np.eye(3); a1=math.sqrt(P[0,0]); a2=P[0,1]/a1; a3=P[0,2]/a1; b2=math.sqrt(P[1,1]-a2*a2); b3=(P[1,2]-a2*a3)/b2; return np.array([[a1,a2,a3],[0,b2,b3]])
K=Kof(RSTAR); W=W_of(K); print('W\n',np.round(W,5)); print('a2/a1 %.5f b2/b3 %.5f'%(W[0,1]/W[0,0],W[1,1]/W[1,2])); l=(W**2).sum(0); print('lengths^2',np.round(l,4)); an=np.degrees(np.arctan2(W[1],W[0])); print('angles',np.round(an,3)); print('areas',[round(float(W[0,i]*W[1,j]-W[0,j]*W[1,i]),4) for i,j in((1,2),(0,2),(0,1))]); print('W W^T',np.round(W@W.T,4),'eig',np.linalg.eigvalsh(W@W.T))
# statements as functions of (a1,a3,b2,r) with b3 = 1/sqrt2, a2 = r a3/2   [minor and 1:r/2 used]
def f(x):
    a1,a3,b2,r=x; a2=r*a3/2; b3=math.sqrt(.5); K22=a2*a2+b2*b2-.5; K23=a2*a3+b2*b3; u=np.array([a2*b3-a3*b2,a3*0-a1*b3,a1*b2]); u=u/np.linalg.norm(u)
    return dict(half=K23-2*a1*a3,second=K22-r-1.5,sixty=u[0]**2-.25,trace=a1*a1+a3*a3-5.25,para=a1*b2-a2*b3)
import itertools
x0=[W[0,0],W[0,2],W[1,1],RSTAR]
for s in itertools.combinations(('half','second','sixty','trace','para'),4):
    x,i,ok,_=fsolve(lambda q:[f(q)[n] for n in s],x0,full_output=True); print(s,'r = %.5f'%x[3],'b = %.5f K11 %.4f K33 %.4f'%(x[0]*x[1],x[0]**2-.5,x[1]**2),'rest',{n:round(float(v),5) for n,v in f(x).items() if n not in s},ok)
