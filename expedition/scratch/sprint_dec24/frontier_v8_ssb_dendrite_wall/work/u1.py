import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S, faulthandler
faulthandler.dump_traceback_later(45,exit=True)
seed=int(sys.argv[1]); k0=int(sys.argv[2])
rng=np.random.default_rng(seed)
for k in range(k0+1):
    se=('LLZO','LPSCl')[int(rng.integers(2))]; a=10**rng.uniform(0.3,1.4)*1e-6
    c=S.make_case(se,float(rng.uniform(20,60)),a,a*10**rng.uniform(-2.6,-1.7),float(rng.uniform(1,10))*1e6,harden=10**float(rng.uniform(0,1.3)))
    if k==2: c['kappa']=1e4
op=S.ops(); sk=S.skin_loads(c,op)
j=1.3*S.floor_ccd(c)
z=S.start(j,c,op)
print(seed,'a',a*1e6,'w0',c['w0']*1e9,'h',c['harden'],'j',j,'eta F/RT',S.eta_bv(j,c)*S.F/(S.RG*c['T']))
N,M=op.N,op.M
for it in range(40):
    R,A,aux=S.residual(z,j,c,op,sk)
    dz=np.linalg.solve(A,-R)
    b=[np.abs(R[:N]).max(),np.abs(R[N:2*N]).max(),np.abs(R[2*N:2*N+M]).max(),np.abs(R[2*N+M:3*N+M]).max(),abs(R[-1])]
    s=[np.abs(dz[:N]).max(),np.abs(dz[N:2*N]).max(),np.abs(dz[2*N:2*N+M]).max(),np.abs(dz[2*N+M:3*N+M]).max(),abs(dz[-1])]
    line=c['sigma']+S.F/S.VLI*S.eta_bv(j,c)
    print(it,' '.join('%8.1e'%q for q in b),'|',' '.join('%8.1e'%q for q in s),'| pmax/line %.3f Jmax %.2e Jmin %.2e we/w0 %.2f'%(aux['p'].max()/line,z[N:2*N].max(),z[N:2*N].min(),aux['we'].max()/c['w0']))
    if max(b)<1e-8 and max(s)<1e-8: break
    z=z+dz*min(1,1.5/max(s[0],1e-30),6/max(s[3],1e-30))
