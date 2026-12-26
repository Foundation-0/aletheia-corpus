"""Integer kite search with a one-coordinate inverse and multistart. Sampled."""
import numpy as np
from scipy.optimize import root
def check(a,t,b,U,V,starts,show=False):
    sites=np.array([[1,0],[-1,0],[0,t],[0,-b]])
    def f(p,full=False):
        r=sites-p
        R=np.maximum(1.e-60,np.sum(r*r,axis=1))
        l=np.array([0,0,U,V])*np.log(10)-(1+a/2)*np.log(R)
        w=np.exp(l-max(l))
        w/=sum(w)
        if full: return np.linalg.eigvalsh((a+2)*r.T@np.diag(w/R)@r-np.eye(2))
        return w@r
    roots=[]
    for p in starts:
        z=root(f,p,tol=1.e-12).x
        if max(abs(f(z)))<1e-9 and all(np.linalg.norm(z-v)>1e-6 for v in roots):
            roots.append(z)
            if show:print(a,t,b,U,V,z,f(z,True))
    return [(z.tolist(),float(min(f(z,True)))) for z in roots if min(f(z,True))>1.e-6]
if __name__=='__main__':
    rng=np.random.default_rng(4007)
    for a in (14,16,18,20,22,24,26,28,30,32,36,40,50):
        n=300000
        d=1+a/2
        x=rng.uniform(.015,.55,n)
        y=rng.uniform(.9,2.8,n)
        L=np.tanh(d*np.arctanh(2*x/(1+x*x+y*y)))
        s=L/x-1
        b=rng.integers(2,12,n)
        t=rng.integers(2,12,n)
        u=(y+s*(b+y))/(t+b)
        v=s-u
        K=(u>0)&(v>0)
        S=0j
        for h,l,w in [(1-x,-y,(1+L)/2),(-1-x,-y,(1-L)/2),(-x,t-y,u),(-x,-b-y,v)]:
            S+=w*(h+1j*l)/(h-1j*l)
        K&=(1+s)*(1-1/d)-abs(S)>1e-4
        rm,rt,rb=(1-x)**2+y*y,x*x+(t-y)**2,x*x+(b+y)**2
        W=np.log10((1+L)/2)+d*np.log10(rm)
        U=np.log10(np.maximum(u,1e-30))+d*np.log10(rt)-W
        V=np.log10(np.maximum(v,1e-30))+d*np.log10(rb)-W
        K&=(abs(V-np.rint(V))<.06)&(abs(U-np.rint(U))<.08)&(V>=(2*d-1)*np.log10(b)-2)&(V<(2*d-1)*np.log10(b)+.2)&(V<21)&(U>0)
        rec=[]
        for i in np.where(K)[0]:
            h,j=int(round(U[i])),int(round(V[i]))
            M=check(a,t[i],b[i],h,j,[[x[i],y[i]],[0,-.25],[0,-.12],[0,-.4]])
            if len(M)>1 and any(abs(z[0][0])<1e-5 for z in M) and any(abs(z[0][0])>.001 for z in M):
                rec.append((min(v[1] for v in M),int(t[i]),int(b[i]),h,j,M))
        if rec: print(a,sorted(rec,reverse=True)[0],flush=True)
