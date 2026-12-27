import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/explore')
from a import run
from math import exp
B=2.09;q=1.0
def emb(eta,Tc,law,x0=(.5,3.5),H=4.,dt=1/1000):
    # law params (u0,K,Tset,Kc,cset)
    u0,K,Ts,Kc,cs=law
    k=lambda T:exp(25-87.5/T)
    def fT(c,T,e,tc): 
        return q*(3.5-T)+B*k(T)*c-e*(u0+K*(T-Ts)+Kc*(c-cs))*(T-tc)
    def mn(f,cs_,es,ts): return min(f(c,e,t) for c in cs_ for e in es for t in ts)
    cl=ch=x0[0];Tl=Th=x0[1];Jl=Jh=0;Tm=0;umin=1e9;umax=-1e9
    for i in range(int(H/dt)):
        dl=min(fT(c,Tl,e,t) for c in(cl,ch) for e in eta for t in Tc)
        dh=max(fT(c,Th,e,t) for c in(cl,ch) for e in eta for t in Tc)
        dcl=q*(1-cl)-k(Th)*cl; dch=q*(1-ch)-k(Tl)*ch
        Jl+=dt*k(Tl)*cl;Jh+=dt*k(Th)*ch
        cl+=dt*dcl;ch+=dt*dch;Tl+=dt*dl;Th+=dt*dh
        Tm=max(Tm,Th)
        umin=min(umin,u0+K*(Tl-Ts)+Kc*(cl-cs)); umax=max(umax,u0+K*(Th-Ts)+Kc*(ch-cs))
        if Th>4.5 or cl<0: return 'blow',i*dt
    return [round(v,4) for v in (cl,ch,Tl,Th,Tm,Jl,Jh,umin,umax)]
for law in [(2.2,40,3.65,9,.27),(2.2,30,3.65,9,.27),(2.2,30,3.65,12,.27),(2.2,20,3.65,9,.27),(2.2,40,3.66,12,.26)]:
    print(law)
    print(' pt',run(1,0,law=lambda c,T:law[0]+law[1]*(T-law[2])+law[3]*(c-law[4]),H=4.))
    for e in [(1,1),(.9,1.1),(.9,1),(.95,1.),(.9,.925),(1.075,1.1)]:
        for t in [(3,3),(2.95,3.05),(2.95,2.975),(3.025,3.05)]:
            print('  ',e,t,emb(e,t,law))
