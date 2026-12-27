def run(L=.1,b=1.,u=lambda P,O:.35,r=1.,kap=.5,a=2.,d=2.,sig=.4,Oc=.5,D=.25,x0=(.4,.7),H=12.,dt=1/500,Pl=1.25):
    P,O=x0;s=0;trig=None;t=0;J=0;Pm=P;Om=O;tl=None
    def f(P,O,s):
        uu=u(P,O)
        return L+uu-b*P+r*(1+kap*(1-O))*P**4/(1+P**4)+sig*s, a*(1-O)-d*P*O, uu
    for i in range(int(H/dt)):
        if trig is None and O<=Oc: trig=round(t,3)
        s=1 if trig is not None and t>=trig+D else 0
        A=f(P,O,s);M=f(P+dt/2*A[0],O+dt/2*A[1],s)
        P+=dt*M[0];O+=dt*M[1];J+=dt*M[2];t+=dt
        Pm=max(P,Pm);Om=min(O,Om)
        if P>Pl and tl is None: tl=round(t,3)
    return dict(P=round(P,3),O=round(O,3),J=round(J,3),Pm=round(Pm,3),Om=round(Om,3),trig=trig,tl=tl)
if __name__=="__main__":
    for L in (.05,.08,.1,.11,.12,.13,.14,.15,.18,.2): print(L,run(L))
    for K in (0.5,1,2,4):
      for Ps in (.6,.7,.8):
        for L in (.08,.14):
          for b in (.95,1.05): print(K,Ps,L,b,run(L,b,u=lambda P,O:.35-K*(P-Ps)))
