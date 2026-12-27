import math
R=8.314462618; sig=5.670374419e-8
C=5400.
RX=[("sei",1.667e15,135080.,61000.),("an",2.5e13,135080.,2.03e6),("ca",2.667e12,139600.,9.5e5),("el",5.14e25,274000.,1.63e5)]
def k(A,E,T): return A*math.exp(-E/(R*T))
def f(s,P,hA,Ta,eA):
    T=s[0]; d=[0]*5; q=0
    for i,(n,A,E,H) in enumerate(RX):
        r=k(A,E,T)*(1-s[i+1]); d[i+1]=r; q+=H*r
    d[0]=(q+P-hA*(T-Ta)-eA*sig*(T**4-Ta**4))/C
    return d
def step(s,h,*a):
    k1=f(s,*a);k2=f([x+h/2*y for x,y in zip(s,k1)],*a);k3=f([x+h/2*y for x,y in zip(s,k2)],*a);k4=f([x+h*y for x,y in zip(s,k3)],*a)
    return [x+h/6*(a_+2*b+2*c+d) for x,a_,b,c,d in zip(s,k1,k2,k3,k4)]
def run(s,t,tend,a,stop=523.15):
    pk=s[0]
    while t<tend-1e-9:
        d=f(s,*a); h=min(tend-t,60.,0.2/max(abs(d[0]),1e-9)); s=step(s,h,*a); t+=h; pk=max(pk,s[0])
        if s[0]>stop: return s,t,pk
        if d[0]<0 and s[0]<330: break
    return s,t,pk
if __name__=="__main__":
    print("T1")
    for eA in (0.004,):
      for hA in (0.3,0.4,0.5):
        for Tl in (354,357,360,362):
            # choose P so linear equilibrium is Tl
            Tn=298.15;Ta=298.15
            J=-hA-4*eA*sig*Tn**3+sum(H*k(A,E,Tn)*E/(R*Tn*Tn) for _,A,E,H in RX)
            q0=sum(H*k(A,E,Tn) for _,A,E,H in RX)
            P=-J*(Tl-Tn)-q0
            s,t,pk=run([Tn,0,0,0,0],0,4e5,(P,hA,Ta,eA))
            print(hA,Tl,"P",round(P,2),"end",[round(x,4) for x in s],t/3600)
    print("T2")
    for hon in (4.,6.,9.):
      for P in (60.,150.,):
        a_off=(P,0.5,308.15,0.004); a_on=(P,hon,308.15,0.004)
        s0=[308.15+P/hon,0,0,0,0]
        lo,hi=0,1e5
        for _ in range(40):
            m=(lo+hi)/2
            s,t,pk=run(s0,0,m,a_off)
            if s[0]<523:
                s,t,pk=run(s,t,t+4e4,a_on)
            if s[0]>523: hi=m
            else: lo=m
        s,_,_=run(s0,0,lo,a_off)
        # trap-critical: first time f_on(T;z)>=0
        l2,h2=0,hi
        for _ in range(40):
            m=(l2+h2)/2; q,_,_=run(s0,0,m,a_off)
            if f(q,*a_on)[0]>0: h2=m
            else: l2=m
        print(hon,P,"crit",lo,"trapcrit",l2,"gap%",100*(lo-l2)/lo,[round(x,4) for x in s], f(s,*a_off)[0])
