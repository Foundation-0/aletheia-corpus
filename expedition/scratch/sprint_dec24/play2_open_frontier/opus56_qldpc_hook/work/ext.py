import sys
src=open('core.py').read().split("A=list(sel)")[0]
sys.argv=['x','L','1'];
import os
R=int(os.environ['RR']); src=src.replace("R=2","R=%d"%R)
exec(src)
for x in sel: sol.add_clause([x])
r=sol.solve();print('R',R,r)
if r and R>=5:
    M=set(x for x in sol.get_model() if x>0); T={e:next(t for t in range(D) if v(e,t) in M) for e in E}
    for i in range(-R+1,R):
        print(' '.join('%d%d|%d%d'%(T['XL',0,i,j],T['XL',1,i,j],T['XR',0,i,j],T['XR',1,i,j]) for j in range(-R+1,R)))
