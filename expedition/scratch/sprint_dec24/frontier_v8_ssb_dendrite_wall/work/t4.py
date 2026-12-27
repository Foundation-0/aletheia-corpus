import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S
se,h=sys.argv[1],float(sys.argv[2]); t=time.time(); op=S.ops(); print(se,h,'ops',round(time.time()-t,2),op.N)
n=[0]; o=S.newton
def nt(*a,**k):
    n[0]+=1; return o(*a,**k)
S.newton=nt
for a,w in ((20,2e-7),(2,2e-8),(.5,5e-9)):
    c=S.make_case(se,25,a*1e-6,w,5e6,harden=h); t=time.time(); n[0]=0
    try:
        j,r=S.ccd(c); fl=S.floor_ccd(c); print(a,'ccd',j/10,'floor',fl/10,'ratio',j/fl,'calls',n[0],'t',round(time.time()-t,2),'res %.1e'%r['residual'],'q',r['charge'],'ff %.1e'%r['farfield'])
    except S.CheckError as e: print(a,'FAIL',e,'calls',n[0],'t',round(time.time()-t,2))
