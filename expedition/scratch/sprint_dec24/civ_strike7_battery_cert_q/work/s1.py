from scout import *
eA=0.004
for eA in (0.0,0.002,0.004):
  for hA in (0.1,0.15,0.2,0.25):
    for Tl in (350,354,356,358,360):
        Tn=308.15;Ta=308.15
        J=-hA-4*eA*sig*Tn**3+sum(H*k(A,E,Tn)*E/(R*Tn*Tn) for _,A,E,H in RX)
        q0=sum(H*k(A,E,Tn) for _,A,E,H in RX)
        P=-J*(Tl-Tn)-q0
        s,t,pk=run([Tn,0,0,0,0],0,3e5,(P,hA,Ta,eA))
        print(eA,hA,Tl,"P",round(P,2),"end",[round(x,3) for x in s],round(t/3600,1))
