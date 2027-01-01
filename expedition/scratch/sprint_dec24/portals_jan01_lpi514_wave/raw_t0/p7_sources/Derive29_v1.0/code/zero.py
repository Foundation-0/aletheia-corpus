"""K + 1/2 as two points of 'analytic' waves: at a given place every turn more multiplies a wave by one factor q, psi_m = N_m q^m f (zero modes on a tube, turned states of spin 1).
K + 1/2 = F1 v(q1) v(q1)^T + F2 v(q2) v(q2)^T , v(q) = (q^2, mu q, 1)  (order m = 2, 1, 0 ; scale of q free) : five numbers again. mu^2 = N1^2/(N0 N2) ; round sphere with three zero modes: mu^2 = 2 ; plane (Gauss) sqrt2 ; disc 2/sqrt3 """
import json, math, numpy as np
from scipy.optimize import brentq
from model import Kof
J=json.load(open('kdata.json'))['all']; x0=np.array(J['x']); C=np.array(J['C'])
def AB(W,H,c1,c3,s2): return math.sqrt(W)*np.array([c1,1,c3]),math.sqrt(H)*np.array([0,s2,1.])
def turned(x):
    A,B=AB(*x); R=lambda v:v[0]*v[2]/v[1]**2; f=lambda t:R(A-t*B)-R(B+t*A)
    ts=np.linspace(1e-4,.9,400); v=[f(t) for t in ts]; out=[]
    for a,b,u,w in zip(ts,ts[1:],v,v[1:]):
        if u*w<0: out.append(brentq(f,a,b))
    t=out[0]; n=1/math.sqrt(1+t*t); a=(A-t*B)*n; b=(B+t*A)*n; mu2=1/R(a)
    q1=a[0]/a[1]; q2=b[0]/b[1]       # q in units of mu-scaled steps: v = (q^2/.., ..)
    return np.array([mu2,q1/q2,a@a,b@b,a[1]**2,b[1]**2,q1,q2,t]),a,b
if __name__=='__main__':
    nm=('mu^2','q1/q2','F1|v1|^2','F2|v2|^2','a2^2','b2^2','q1','q2','t')
    y,a,b=turned(x0); Jm=np.array([(turned(x0+np.eye(5)[i]*x0[i]*1e-4)[0]-turned(x0-np.eye(5)[i]*x0[i]*1e-4)[0])/(2e-4*x0[i]) for i in range(5)]).T; e=np.sqrt(np.diag(Jm@C@Jm.T))
    for r in(9.7892,math.sqrt(96)):
        d=1/r; z,a,b=turned([1+r,.5,2/3,2*d,1.5]); print('simple numbers, 1/delta = %.4f:'%r,{n:round(float(v),4) for n,v in zip(nm,z)}); print('   near end',np.round(a,4),' far end',np.round(b,4))
    print('data:',{n:'%.4f(%.4f)'%(v,s) for n,v,s in zip(nm,y,e)})
    for r in(20,50,200,1000): z,_,_=turned([1+r,.5,2/3,2/r,1.5]); print('1/delta = %d: 1/(mu^2 delta) = %.4f, q1/q2 * delta = %.4f, t*... %.4f'%(r,r/z[0],z[1]/r,z[8]))
