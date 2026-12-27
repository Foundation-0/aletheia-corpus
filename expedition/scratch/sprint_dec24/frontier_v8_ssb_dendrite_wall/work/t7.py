import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S
op=S.ops(); N,M=op.N,op.M; its=[0]; o=S.residual
def cnt(*a,**k): its[0]+=1; return o(*a,**k)
S.residual=cnt
for se in ('LLZO','LPSCl'):
  for h in (1,10,100):
    for a,w in ((20e-6,2e-7),(.5e-6,5e-9)):
      c=S.make_case(se,25,a,w,5e6,harden=h); fl=S.floor_ccd(c); j=1.3*fl; sk=S.skin_loads(c,op); t=time.time(); its[0]=0
      try: r=S.newton(S.start(j,c,op),j,c,op,sk); msg='direct ok %.1e'%r[2]
      except S.CheckError as e: msg='direct FAIL '+str(e)
      n1=its[0]; its[0]=0
      try: jc,r=S.ccd(c); m2='ccd %.5g floor %.5g ratio %.4f res %.1e ff %.1e Jmin %.1e'%(jc/10,fl/10,jc/fl,r['residual'],r['farfield'],r['jn'].min())
      except S.CheckError as e: m2='FAIL '+str(e)
      print(se,h,a*1e6,msg,n1,'|',m2,'its',its[0],'t',round(time.time()-t,2),flush=True)
