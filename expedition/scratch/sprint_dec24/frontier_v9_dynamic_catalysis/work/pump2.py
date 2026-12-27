# numeric check of second-order pumping theory + resonance iff-condition
import numpy as np
from fast import ev
rng=np.random.default_rng(3); I=[0,1,2];Jn=[1,2,0]
def theory(lk,G,b,a,w):
    p=np.exp(-np.array([0,*G]));p/=p.sum(); st=np.array([G[0],G[1]-G[0],-G[1]])
    K=np.exp(lk-b*st)*p[[0,1,2]]
    L=np.zeros((3,3))
    for s,(i,j) in enumerate(zip(I,Jn)): L[i,i]+=K[s];L[j,j]+=K[s];L[i,j]-=K[s];L[j,i]-=K[s]
    g=np.array([0,1.,a]); s=np.array([1,a-1,-a])
    q=np.zeros(3)
    for k,(i,j) in enumerate(zip(I,Jn)): q[i]+=s[k]*b[k]; q[j]+=s[k]*(1-b[k])
    P=np.diag(p); R=(1/K).sum()
    J=lambda w:(0.5*(s**2*(2*b-1)).sum()+ (q@np.linalg.solve(1j*w*P+L+1e-14*np.outer(p,p),L@g+0j)).real)/R
    M=np.diag(1/p)@L; lam=np.sort(np.linalg.eigvals(M).real)[1:]
    Qinf=q@M@M@g; Mi=np.linalg.pinv(M); 
    # low frequency coefficient via Drazin inverse
    PP=np.eye(3)-np.outer(np.ones(3),p); D=np.linalg.inv(M+np.outer(np.ones(3),p))-np.outer(np.ones(3),p); Q0=-(q@D@D@g)
    return np.array([J(x) for x in np.atleast_1d(w)]),lam,Qinf,Q0,R,(s**2*(b-.5)).sum()/R
bad=0;n=0;res=0
for t in range(4000):
    lk=rng.normal(0,1.5,3);G=rng.normal(0,1.5,2);a=rng.uniform(-1.5,2.5);b=rng.uniform(.2,.8,3) if t%2 else np.full(3,rng.uniform(.35,.65))
    lam=theory(lk,G,b,a,1.)[1]
    w=np.logspace(np.log10(lam[0])-4,np.log10(lam[1])+4,1200); J,lam,Qi,Q0,R,Jinf=theory(lk,G,b,a,w)
    top=J.max(); ends=max(0,Jinf); peak=top>ends+1e-6*max(abs(J).max(),1e-300)
    pred=(Qi>0) and (Q0>0); n+=1; res+=pred; bad+= (peak!=pred)
print('cases',n,'resonant',res,'mismatch',bad)
# direct check vs nonlinear simulation: small sine as 32-level staircase
for t in range(4):
    lk=rng.normal(0,1,3);G=rng.normal(0,1,2);a=2.0 if t%2 else -.7;b=np.full(3,.5) if t<2 else np.array([.6,.5,.45])
    lam=theory(lk,G,b,a,1.)[1]; ws=np.array([.1,1,10])*np.sqrt(lam.prod())
    th=theory(lk,G,b,a,ws)[0]; Kk=64; eps=.02; ph=(np.arange(Kk)+.5)/Kk*2*np.pi; e=eps*np.sin(ph)
    st=np.array([G[0],G[1]-G[0],-G[1]])+e[:,None]*np.array([1,a-1,-a])
    num=[]
    for w in ws:
        fl,_=ev(I,Jn,3,st[None][:, :8]*0+st[None][:, :8],lk,b,np.ones((1,8))) if False else (None,None)
        from scipy.linalg import expm
        T=2*np.pi/w; M=np.eye(3); Es=[]
        for k in range(Kk):
            kp=np.exp(lk-b*st[k]);km=np.exp(lk+(1-b)*st[k]);W=np.zeros((3,3))
            for s,(i,j) in enumerate(zip(I,Jn)): W[j,i]+=kp[s];W[i,i]-=kp[s];W[i,j]+=km[s];W[j,j]-=km[s]
            X=expm(np.block([[W,np.eye(3)],[np.zeros((3,6))]])*T/Kk); Es.append((X[:3,:3],X[:3,3:],kp,km)); M=X[:3,:3]@M
        A=np.vstack([M-np.eye(3),np.ones(3)]);p=np.linalg.lstsq(A,np.array([0,0,0,1.]),rcond=None)[0]; F=0
        for E,S,kp,km in Es: o=S@p/T; F+=(kp*o[I]-km*o[Jn]).mean(); p=E@p
        num.append(F/(eps**2/2))
    print(np.array(num),th)
