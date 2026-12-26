"""Sampled discovery only. Prescribe a stationary off-axis pair and scan the axis."""
import numpy as np
rng=np.random.default_rng(351871)
for al in [12,14,16,18,20,22,24,26,28,30,32,40,50]:
    tested=good=both=0;best=1e9
    for it in range(24):
        n=10000
        a=al if al!='continuous' else np.exp(rng.uniform(-5,4,n))
        d=a/2+1
        x=rng.uniform(.0002,.98,n)**2
        y=np.exp(rng.uniform(-0.6,1.4,n))
        L=np.tanh(d*np.arctanh(2*x/(1+x*x+y*y)))
        s=L/x-1
        b=np.exp(rng.uniform(.25,2.5,n))
        t=y+(y/np.maximum(s,.00001))*(1+np.exp(rng.uniform(-1,4,n)))
        t=np.maximum(t,y/(1-x)+rng.uniform(0,1,n)*.01)
        u=(y+s*(b+y))/(t+b)
        v=s-u
        K=(u>0)&(v>0)
        tested+=K.sum()
        S=0j
        for h,l,w in [(1-x,-y,(1+L)/2),(-1-x,-y,(1-L)/2),(-x,t-y,u),(-x,-b-y,v)]:
            S+=w*(h+1j*l)/(h-1j*l)
        K&=(1+s)*(1-1/d)-abs(S)>1e-7
        good+=K.sum()
        if not np.any(K): continue
        rm,rt,rb=(1-x)**2+y*y,x*x+(t-y)**2,x*x+(b+y)**2
        W=np.log((1+L)/2) + d*np.log(rm)
        U=(np.log(u[K])+np.broadcast_to(d,x.shape)[K]*np.log(rt[K]))-W[K]
        V=(np.log(v[K])+np.broadcast_to(d,x.shape)[K]*np.log(rb[K]))-W[K]
        x,y,b,t,d=(np.broadcast_to(j,x.shape)[K,None] for j in (x,y,b,t,d))
        U,V=U[:,None],V[:,None]
        def field(z):
            f=U+(1-2*d)*np.log(t-z)+d*np.log1p(z*z)
            g=V+(1-2*d)*np.log(b+z)+d*np.log1p(z*z)
            return np.exp(np.minimum(f,600))-np.exp(np.minimum(g,600))-2*z
        z=np.hstack([np.zeros_like(y), y*np.linspace(.00001,1,36), -b*np.linspace(.001,.999,50),
                 -b*np.geomspace(.0000001,.1,18),t*np.linspace(.001,.999,35)])
        z.sort(axis=1)
        F=field(z)
        I,J=np.where((F[:,1:]>0)&(F[:,:-1]<0))
        if not len(I):continue
        both+=len(I)
        lo,hi=z[I,J,None],z[I,J+1,None]
        b,t,d,U,V,x,y=(e[I] for e in (b,t,d,U,V,x,y))
        for k in range(38):
            z=(lo+hi)/2
            M=field(z)>0
            hi=np.where(M,z,hi)
            lo=np.where(M,lo,z)
        H=4*d/(1+z*z)-2-np.exp(np.minimum(U+d*np.log1p(z*z)-2*d*np.log(t-z),600))-np.exp(np.minimum(V+d*np.log1p(z*z)-2*d*np.log(b+z),600))
        score=np.where(H>1e-5,np.maximum(np.maximum(V,U),0)-np.minimum(np.minimum(U,V),0),1e9)
        if score.min()<best:
            best=score.min()
            i=score.argmin()
            print('HIT',[j[i,0].item() for j in (x,y,b,t,d,U,V,z,H)],flush=True)
            pass
    print(al,tested,good,both,flush=True)
