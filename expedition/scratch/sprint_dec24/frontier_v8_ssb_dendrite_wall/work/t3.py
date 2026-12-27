import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S
t=time.time(); op=S.ops(); print('ops',round(time.time()-t,2),op.N,op.M, 'cond dq',np.linalg.cond(op.dq))
print('K uniform',op.kvec.sum()/math.sqrt(math.pi)-S.Y_UNIFORM)
def trace(c,j,z,label,itmax=25):
    sk=S.skin_loads(c,op); R,A,x=S.residual(z,j,c,op,sk)
    print('--',label)
    # jacobian check
    d=np.random.default_rng(0).normal(size=len(z)); h=1e-6
    Jd=(S.residual(z+h*d,j,c,op,sk)[0]-S.residual(z-h*d,j,c,op,sk)[0])/(2*h); print('jac err',np.abs(Jd-A@d).max()/np.abs(Jd).max())
    for it in range(itmax):
        nr=np.abs(R).max(); N,M=op.N,op.M
        print(it,'%.2e'%nr,'arg',np.abs(R).argmax(),'r1 %.1e r2 %.1e r3 %.1e r4 %.1e'%(np.abs(R[:N]).max(),np.abs(R[N:N+M]).max(),abs(R[N+M]),np.abs(R[N+M+1:]).max()),'p %.1f'%(x['p'].max()/1e6),'J %.2e %.2e'%(x['J'].min(),x['J'].max()),'w %.2e'%x['w'].min())
        if nr<1e-10: return z
        dz=np.linalg.solve(A,-R); lam=min(1,1/np.abs(dz[:N]).max(),4/np.abs(dz[N+M:2*N+M]).max())
        for _ in range(12):
            R2,A2,x2=S.residual(z+lam*dz,j,c,op,sk)
            if np.isfinite(R2).all() and np.abs(R2).max()<(1-.1*lam)*nr: break
            lam/=2
        print('   lam %.2e'%lam, 'dL %.1e'%np.abs(dz[:N]).max())
        z=z+lam*dz; R,A,x=R2,A2,x2
c=S.make_case('LLZO',25,.5e-6,5e-9,1e6); j=1.3*S.floor_ccd(c); print('j',j)
trace(c,j,S.start(j,c,op),'direct',12)
c1=dict(c,A=c['A']*1e4); trace(c1,j,S.start(j,c1,op),'soft',12)
