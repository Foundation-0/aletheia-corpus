from four import *
from scipy.optimize import brentq
def stair(X,kind,C=20.,Rs=1.0,Kk=24,o=O):
    n=len(X);T=np.exp(X[:,-1]);x=(np.arange(Kk)+.5)/Kk
    if kind=='sine':U=X[:,1:2]+X[:,2:3]*np.sin(2*np.pi*x);
    if kind=='saw':U=X[:,1:2]+X[:,2:3]*(2*x-1)
    if kind=='square':U=np.stack([X[:,1]+X[:,2],X[:,1]-X[:,2]],1)
    K=U.shape[1];ts=np.repeat(T[:,None]/K,K,1)
    fl,_=ev(I,Jn,4,(lad(o,X[:,0])[:,None,:]+U[...,None]*o.z)/RT,o.lk,o.b,ts)
    J,FE,eta,_=score(o,U,fl,ts,0.,1);dU=2*np.abs(X[:,2]);RC=Rs*C*1e-6
    cap={'square':C*1e-6*dU**2/eN/T,'saw':C*1e-6*dU**2/eN/T*(.5+RC/T),'sine':C*1e-6*dU**2/eN/T*np.pi**2/2*RC/T/(1+(2*np.pi*RC/T)**2)}[kind]
    use=o.n*(1.229-o.E)*J;e2=np.where(eta>0,use/(use/np.where(eta>0,eta,1)+cap),-1);return J,FE,e2,cap
def soft(X,C=20.,Rs=1.,o=O):
    J,FE,eta,cap=single(X,o,C,2);return J,FE,eta,cap
if __name__=='__main__':
    kind=sys.argv[1];tm=float(sys.argv[2])
    for eta in (.35,.5,.65):
        if kind in('sine','saw','square'):
            f=lambda X:stair(X,kind);x,_=defeas(ob(f,eta),[-1.5,-1.2,0,-9],[1.5,.4,.9,6],80 if kind!='square' else 200,2000,1,x0=[-.4,-.1,.18,-3.7],tmax=tm/3);r=[float(v[0]) for v in f(x[None])]
        else:
            K=int(kind[1:]);f=lambda X:single(X,O,20.,K);d=go('d1',eta,3.,0)[0]
            x0=np.r_[d[0],d[1],d[2],[d[2]]*(K-2),d[3],d[4],[d[4]-1]*(K-2),d[5]]
            x,_=defeas(ob(f,eta),[-1.5]+[-1.6]*K+[-10]*K+[-10],[1.5]+[.5]*K+[0]*K+[6],160,3000,1,x0=x0,tmax=tm/3-3);r=[float(v[0]) for v in f(x[None])]
        print(kind,eta,'TOF %.4g FE %.3f eta %.3f cap/s %.3g'%tuple(r),np.round(x,3),'f=%.3g'%np.exp(-x[-1]),flush=True)
