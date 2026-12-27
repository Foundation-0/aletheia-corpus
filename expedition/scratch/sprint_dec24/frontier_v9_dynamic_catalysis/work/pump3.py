import numpy as np
from scipy.linalg import eigh, expm
rng=np.random.default_rng(3); I=[0,1,2];Jn=[1,2,0]
def modal(lk,G,b,a):
    p=np.exp(-np.array([0,*G]));p/=p.sum(); st=np.array([G[0],G[1]-G[0],-G[1]]); K=np.exp(lk-b*st)*p
    L=np.zeros((3,3))
    for s,(i,j) in enumerate(zip(I,Jn)): L[i,i]+=K[s];L[j,j]+=K[s];L[i,j]-=K[s];L[j,i]-=K[s]
    g=np.array([0,1.,a]); s=np.array([1,a-1,-a]); q=np.zeros(3)
    for k,(i,j) in enumerate(zip(I,Jn)): q[i]+=s[k]*b[k]; q[j]+=s[k]*(1-b[k])
    lam,V=eigh(L,np.diag(p)); lam=lam[1:];V=V[:,1:]
    A=(q@V)*(V.T@(p*g)); R=(1/K).sum()
    return lam,A/R,(s**2*(b-.5)).sum()/R
n=res=bad=0
for t in range(20000):
    lk=rng.normal(0,1.5,3);G=rng.normal(0,1.5,2);a=rng.uniform(-1.5,2.5);b=rng.uniform(.2,.8,3) if t%2 else np.full(3,rng.uniform(.35,.65))
    lam,A,Ji=modal(lk,G,b,a); w=np.logspace(np.log10(lam[0])-5,np.log10(lam[1])+5,1500)
    h=A[0]*lam[0]**2/(lam[0]**2+w**2)+A[1]*lam[1]**2/(lam[1]**2+w**2)   # J2 - Jinf
    sc=abs(A).max(); peak=h.max()>max(0,A.sum())+1e-9*sc
    Si=(A*lam**2).sum(); S0=-(A/lam**2).sum(); pred=Si>0 and S0>0
    if abs(A.sum()+Ji)>1e-9*max(sc,abs(Ji)): print('zero-freq sum rule fails')
    n+=1;res+=pred;bad+=peak!=pred
print('cases',n,'resonant',res,'mismatch',bad)
for t in range(4):
    lk=rng.normal(0,1,3);G=rng.normal(0,1,2);a=2.0 if t%2 else -.7;b=np.full(3,.5) if t<2 else np.array([.6,.5,.45])
    lam,A,Ji=modal(lk,G,b,a); ws=np.array([.1,1,10])*np.sqrt(lam.prod()); Kk=128;eps=.02;e=eps*np.sin((np.arange(Kk)+.5)/Kk*2*np.pi)
    st=np.array([G[0],G[1]-G[0],-G[1]])+e[:,None]*np.array([1,a-1,-a]); num=[]
    for w in ws:
        T=2*np.pi/w;M=np.eye(3);Es=[]
        for k in range(Kk):
            kp=np.exp(lk-b*st[k]);km=np.exp(lk+(1-b)*st[k]);W=np.zeros((3,3))
            for s,(i,j) in enumerate(zip(I,Jn)): W[j,i]+=kp[s];W[i,i]-=kp[s];W[i,j]+=km[s];W[j,j]-=km[s]
            X=expm(np.block([[W,np.eye(3)],[np.zeros((3,6))]])*T/Kk);Es.append((X[:3,:3],X[:3,3:],kp,km));M=X[:3,:3]@M
        p=np.linalg.lstsq(np.vstack([M-np.eye(3),np.ones(3)]),np.array([0,0,0,1.]),rcond=None)[0];F=0
        for E,S,kp,km in Es:o=S@p/T;F+=(kp*o[I]-km*o[Jn]).mean();p=E@p
        num.append(F/(eps**2/2))
    th=[Ji+(A*lam**2/(lam**2+w**2)).sum() for w in ws]
    print('sim',np.round(num,6),'theory',np.round(th,6))
