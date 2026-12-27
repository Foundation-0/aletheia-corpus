import sys;sys.path.insert(0,'../deliverable');sys.dont_write_bytecode=True
import fusion_cert_engine as E
Q=E.Q
for e in (9,10):
  E.LIMIT_=E.LIMIT
  slow=E.Flow(E.GROWTH_BOX[1],E.WALL_BOX[1],E.PUSH,E.RECOVERY_GAIN);fast=E.Flow(E.GROWTH_BOX[1],E.WALL_BOX[0],E.PUSH,E.RECOVERY_GAIN)
  a=slow.begin(E.SAFE_UPGRADE,E.SAFE_UPGRADE);b=fast.begin(E.SAFE_UPGRADE,E.SAFE_UPGRADE);P=E.OUTER["shape"]
  for i in range(int(.29*2**e)):
    a2=slow.push_forward(a,False,e,-slow.limit);b=fast.push_forward(b,False,e,-fast.limit)
    w=(fast.hull(b)[1][0],slow.hull(a)[1][1]);x=(slow.hull(a2)[2][0],slow.hull(a)[2][1])
    lo,hi=0,.4
    f=lambda z:max(E.quad(P,(Q(z),p,q)) for p in w for q in x)
    if f(0.0)>1: lo=float(-(P[0][1]*w[0]+P[0][2]*x[0])/P[0][0])
    m0=f(lo)
    for _ in range(30):
        m=(lo+hi)/2
        if f(m)<1:lo=m
        else:hi=m
    a=a2
    if i%(2**e//40)==0: print(e,i,round(i/2**e,3),'zup',round(float(slow.hull(a)[0][1]),4),'face',round(lo,4),'vmin',round(float(m0),3),'Kx',round(float(482*lo+249*float(w[0])+179*float(x[0])),2), 'w',[round(float(t),3) for t in w],'x',[round(float(t),3) for t in x])
