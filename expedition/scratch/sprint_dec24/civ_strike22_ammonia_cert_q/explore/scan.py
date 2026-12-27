import sys;sys.argv=['x'];exec(open('../explore/inv.py').read().split("jobs=[]")[0])
F_=lambda *v:[Fr(str(u)) for u in v]
jobs=[]
W=[('W1',P((.6,.7),(.095,.11),(.95,.975))),('W2',P((.6,.7),(.05,.065),(.95,.975))),('W3',P((.9,1),(.05,.065),(.975,1)))]
for n,p in W:
  for L in (.2,.22,.25):
    for r in (.7,.8,.9,1):
      for q in (0,.05,.1):
        for Ts in (375,390):
          L_,mm,q_=F_(L,round(L*r,4),q)
          jobs.append((dict(L=L_,m=mm,q=q_,Tset=Fr(Ts),dT=Fr(1,2)),p,f'{n} L{L} r{r} q{q} T{Ts}'))
nc=len(jobs)
for a in (.3,.6,1):
  for L in (.5,.6,1):
    for b in (.08,.13):
      for k in range(12):
        ph=round(1-.01*k,3)
        L_,=F_(L);jobs.append((dict(L=L_,m=L_,q=Fr(1,4),b=F_(b)[0]),P((a,a),(.08,.08),(ph,ph)),f'fold a{a} L{L} b{b} phi{ph}'))
import m
m.KV=.05  # float proto multiplies KP*KV = 3
if __name__=='__main__':
    with Pool(15) as p: R=p.map(job,jobs,chunksize=2)
    for r in R[:nc]:
        if r[2] and r[2][0][1]<518: print(*r)
    print()
    for r in R[nc:]: print(r[0],r[1],r[2])
