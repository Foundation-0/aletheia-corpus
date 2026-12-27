import sys,time
from fast import *
from t3 import free,ladder
I=[0,1,2];Jn=[1,2,0]
def pen(J,S,ok,J0): return np.where(ok,S+60*np.maximum(0,np.log(J0/np.maximum(J,1e-250))),1e6)
def met(st,fl):
    Jm=fl.sum(1);J=Jm.mean(1);D=-(fl*st).sum((1,2));ok=(J>1e-200)&(np.abs(Jm-J[:,None]).max(1)<1e-5*np.abs(J));return J,D/np.where(ok,J,1),ok
def best(z,s,al,de_,lk,b,J0,K=2,seeds=(0,1,2),pop=240,it=700):
    z=np.array(z,float);s=np.array(s,float);lk=np.array(lk,float);b=np.array(b,float)
    def fs(X):
        st=(ladder(X[:,0],al,de_)+X[:,1:2]*z)[:,None,:]; fl,_=ev(I,Jn,3,st,lk,b,np.ones((len(X),1)));return pen(*met(st,fl),J0)
    x,F=de(fs,[-80,-100],[80,40],pop=120,it=400)
    # dynamic: V_k along s (binding or potential knob), common U along z
    L0=ladder(np.zeros(1),al,de_)
    def fd(X):
        V=X[:,:K];U=X[:,K];w=np.exp(X[:,K+1:2*K+1]);T=np.exp(X[:,2*K+1]);ts=w/w.sum(1,keepdims=True)*T[:,None]
        st=L0[:,None,:]+V[...,None]*s+U[:,None,None]*z; fl,_=ev(I,Jn,3,st,lk,b,ts);return pen(*met(st,fl),J0)
    B=(np.inf,None)
    for sd in seeds:
        lo=[-80]*K+[-100]+[-10]*K+[-8-np.log(J0)];hi=[80]*K+[60]+[0]*K+[12-np.log(J0)]
        x0=None if sd%2==0 else np.concatenate([[x[0]]*K,[x[1]],[0]*K,[-np.log(J0)]])
        r=de(fd,lo,hi,pop=pop,it=it,seed=sd,x0=x0)
        if r[1]<B[0]:B=(r[1],r[0])
    return F,B[0],x,B[1]
if __name__=='__main__':
    part=int(sys.argv[1]); t=time.time()
    # binding knob s=(1,al-1,-al), electrons z=(1,1,0) uniform drive
    cases=[(al,d,J0,bb) for bb in ((.5,.5,.5),(0,.5,1)) for al in (-.5,.5,1.4,2) for d in (-15,15) for J0 in (1e-2,10.)]
    for c in cases[part::4]:
        al,d,J0,bb=c; F,F2,x,x2=best((1,1,0),(1,al-1,-al),al,d,[0,0,0],bb,J0)
        fr=free(J0,[0,0,0]) if bb[0]==.5 else float('nan')
        print(c,'line %.2f dyn %.2f free %.2f gain %.2f'%(F,F2,fr,F-F2),np.round(x,1),np.round(x2,2),flush=True)
    print('t',time.time()-t)
