from math import exp
def run(eta,u,Tc=3.0,B=2.09,x0=(0.5,3.5),H=8.0,trip=3.7,D=0.1,rho=0.9,q=1.0,law=None,dt=1/2000):
    c,T=x0; s=0; trig=None; J=0; t=0; Tm=T; tl=None
    def f(c,T,s):
        k=exp(25-87.5/T); uu=law(c,T) if law else u
        return q*(1-c)-k*c, q*(3.5-T)+B*k*c-eta*uu*(1-rho*s)*(T-Tc), k*c
    n=int(H/dt)
    for i in range(n):
        if trig is None and T>=trip: trig=t
        s=1 if trig is not None and t>=trig+D else 0
        a=f(c,T,s); b=f(c+dt/2*a[0],T+dt/2*a[1],s); 
        c+=dt*b[0]; T+=dt*b[1]; J+=dt*b[2]; t+=dt
        Tm=max(Tm,T)
        if T>3.85 and tl is None: tl=t
        if T>4.6: break
    return dict(T=round(T,4),c=round(c,4),J=round(J,4),Tm=round(Tm,4),trig=trig,tl=tl)
if __name__=="__main__":
    for eta in [1.0,.98,.96,.94,.93,.92,.91,.90,.89,.88,.86,.8]:
        print(eta,run(eta,2.4))
    print()
    for K in (20,40):
      for Tset in (3.6,3.65,3.68):
        for eta in (.9,1.1):
          for Tc in (2.95,3.05):
            law=lambda c,T:2.2+K*(T-Tset)
            print(K,Tset,eta,Tc,run(eta,0,Tc=Tc,law=law,H=6))
