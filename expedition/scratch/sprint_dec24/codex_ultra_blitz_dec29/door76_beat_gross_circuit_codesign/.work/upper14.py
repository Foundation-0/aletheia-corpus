from certify import *
s='180-4-14'
c,t,p=read(s)
D={}
for side in 'XZ':
 static=sector(c,t,p,side,True)[0]
 u=sorted(run(static,14)[0][0])
 D[side]=dict(logical=u,projected_min=12,interval=[14,14],faults=[[6,[i],side] for i in u])
save('distances',s,D)
