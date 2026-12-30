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
