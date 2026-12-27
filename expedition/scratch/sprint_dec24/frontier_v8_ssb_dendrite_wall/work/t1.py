import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S
for N in (12,16,24,32,48,64):
    t=time.time(); f=S.fine_elastic(N); print(N, f['kvec'].sum()/math.sqrt(math.pi)-S.Y_UNIFORM, (f['kvec']@f['s'])/math.sqrt(math.pi), f['kvec']@f['s']**-0.5, time.time()-t)
t=time.time(); S.ops(32,28); print('ops',time.time()-t)
c=S.make_case('LLZO',25,20e-6,2e-7,5e6)
for N,M in ((16,16),(24,20),(32,28),(48,40),(64,56)):
    S.ops(N,M); t=time.time(); r=S.solve(20.,c,N,M); print(N,M,r['K'],r['charge'],r['farfield'],r['residual'],r['p'].max()/1e6,r['w'].max()*1e9,r['jn'].min(),r['jn'].max(),time.time()-t)
print('floor',S.floor_ccd(c)/10)
for N,M in ((16,16),(24,20),(32,28),(48,40),(64,56)):
    t=time.time(); j,r=S.ccd(c,N,M); print(N,'ccd mA/cm2',j/10, r['K'],time.time()-t)
