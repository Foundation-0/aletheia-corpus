from m import *
S=2.
print('baseline load sweep')
for a in (1.,.7):
 for b in (.10,.13):
  M=Mod(S=S,a=a)
  for L in (1,.8,.7,.65,.6,.55,.5,.4):
    x,_=M.run([490,460,150],lambda t:(L,L,.25,dict(b=b)),500,h=.1)
    print(a,b,L,[round(z,1) for z in x],round(M.f(x,L,L,.25,b=b)[1][0]))
print('ctl')
for (a,i,phi) in ((1,.05,1),(.7,.11,.9),(.7,.05,.9),(1,.11,1)):
  M=Mod(S=S,a=a,i=i,phi=phi)
  for L,rr,q,Ts in ((1,1,.25,375),(1,1,.2,375),(.6,1,.2,375),(.4,1,.15,375),(.3,1,.1,375),(.2,1,.05,375),(.2,1.3,.05,375),(.15,1,.05,375),(.15,1.2,0.02,375)):
    x,tr=M.run([480,460,150],lambda t:(L,L*rr,q,dict(Tset=Ts)),400,h=.1)
    print(a,i,phi,'L',L,rr,q,[round(z,1) for z in x],round(M.f(x,L,L*rr,q,Tset=Ts)[1][0]),'max',round(max(r[1] for r in tr)),round(max(r[2] for r in tr)))
