# Model 1 cycle: does a second site on the same line, with spillover of both intermediates, close the scaling penalty?
import sys,time
from nlpy import *; from t3 import free,ladder
from m1b import met,best
I=[0,1,2];Jn=[1,2,0];z=np.array([1,1,0.]);b=np.full(3,.5)
def pen(J,S,ok,J0):return np.where(ok,S,1e9),np.where(ok,np.maximum(0,np.log(J0/np.maximum(J,1e-250))),1e3)
def dual(X,al,de_,ksp=1e6):
    GA,GB,x,U=X.T;L=np.concatenate([ladder(GA,al,de_),ladder(GB,al,de_),(GB-GA)[:,None],(al*(GB-GA))[:,None]],1)
    ra=[[i,-1] for i in I]+[[i+3,-1] for i in I]+[[1,3],[2,3]];pr=[[j,-1] for j in Jn]+[[j+3,-1] for j in Jn]+[[0,4],[0,5]]
    zz=np.r_[z,z,0,0];fl,y,bad=nls(ra,pr,zz,np.full(8,.5),np.r_[np.zeros(6),np.log([ksp]*2)],np.zeros((6,6)),L,U[:,None],np.ones((len(X),1)),[0,3],np.stack([x,1-x],1))
    f=fl[:,0];J=f[:,2]+f[:,5];D=-(f*(L+U[:,None]*zz)).sum(1);ok=(J>1e-200)&(np.abs(f[:,0]+f[:,3]-J)<1e-3*np.abs(J));return J,D/np.where(ok,J,1),ok
if __name__=='__main__':
    p=int(sys.argv[1])
    for al,d,J0 in [(.5,-15,10.),(1.4,15,10.),(2,15,10.),(.5,-15,.01),(1.,15,1.),(-.5,-15,1.),(2,15,1.),(.5,15,1.)][p::4]:
        F,F2,x,x2=best((1,1,0),(1,al-1,-al),al,d,[0,0,0],(.5,.5,.5),J0,seeds=(0,1),pop=150,it=350)
        with np.errstate(all='ignore'):xd,Fd=defeas(lambda X:pen(*dual(X,al,d),J0),[-60,-60,.02,-60],[60,60,.98,20],100,600,0,x0=[x[0],x[0]+.1,.5,x[1]],tmax=12)
        print((al,d,J0),'single %.2f  dual %.2f  pulsed(binding knob) %.2f  floor %.2f'%(F,Fd,F2,free(J0,[0,0,0])),np.round(xd,2),np.round(x2,2),flush=True)
