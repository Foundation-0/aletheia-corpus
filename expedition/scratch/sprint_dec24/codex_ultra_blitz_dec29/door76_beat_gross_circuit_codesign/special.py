from upper import *
from certify import save,dem
slug='144-12-12-r'
c,t,p=read(slug)
save('dem',slug,dem(c,t))
D={}
for side in 'XZ':
 u,w=single(c,t,p,side)
 D[side]=dict(logical=u,projected_min=9,interval=[11,11],faults=w)
save('distances',slug,D)
slug='180-12-12'
c,t,p=read(slug)
save('dem',slug,dem(c,t))
D={}
for side,u,a,b,hook,end in [
 ('X',[80,72,108,98,178,70,61,131,122,2,13,0],61,80,[2,[241,80],"XI"],0),
 ('Z',[88,116,108,79,115,135,45,133,51,35,16,0],133,108,[5,[43,313],"IZ"],8)]:
 w=sorted([hook]+[[end,[q],side] for q in u if q not in (a,b)])
 D[side]=dict(logical=sorted(u),projected_min=10,interval=[11,11],faults=w)
save('distances',slug,D)
slug='180-12-12-b'
c,t,p=read(slug)
save('dem',slug,dem(c,t))
D={}
for side,u in [('X',[147,71,10,52,142,66,5,47,137,61,57,0]),('Z',[179,131,117,8,97,70,68,122,108,139,1,0])]:
 D[side]=dict(logical=sorted(u),projected_min=10,interval=[12,12],faults=[[8,[q],side] for q in sorted(u)])
save('distances',slug,D)
