from m import *
for S in (.5,1.,2.,4.):
  M=Mod(S=S)
  for b in (.05,.1,.13,.16,.2,.25):
    x,_=M.run([490,460,150],lambda t:(1.,1.,.25,dict(b=b)),200,h=.1)
    print(S,b,[round(z,1) for z in x],round(M.f(x,1,1,.25,b=b)[1][0]))
