import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S
op=S.ops(); N,M=op.N,op.M
c=S.make_case('LLZO',25,20e-6,2e-7,5e6,harden=10); j=1.3*S.floor_ccd(c); sk=S.skin_loads(c,op)
z=None; A=c['A']*1e8; prev=None; t0=time.time(); fac=.1; k=0
while time.time()-t0<12 and k<40:
    k+=1; b=dict(c,A=A); g=S.start(j,b,op) if z is None else S.rescale((z,S.free_gradient(j,dict(c,A=prev)),N),j,b)
    try:
        z,x,nr=S.newton(g,j,b,op,sk); prev=A
        J=x['J']; print('ok %.1e'%(A/c['A']),'%.1e'%nr,'Jmin/max %.2e %.2e'%(J.min(),J.max()),'q %.1e %.1e'%(x['qh'].min(),x['qh'].max()),'p',(x['p'][::12]/1e6).round(1)); A=max(A*fac,c['A'])
        if prev==c['A']: break
    except S.CheckError as e:
        print('  fail %.1e'%(A/c['A']),e); fac=math.sqrt(fac); A=prev*fac
        if fac>.93: break
# look at the stalled step
b=dict(c,A=A); g=S.rescale((z,S.free_gradient(j,dict(c,A=prev)),N),j,b); R,AA,x=S.residual(g,j,b,op,sk)
for it in range(8):
    dz=np.linalg.solve(AA,-R); i=np.abs(dz[:N]).argmax(); lam=min(1,1/np.abs(dz[:N]).max())
    print('it',it,'nr %.2e arg %d'%(np.abs(R).max(),np.abs(R).argmax()),'dLmax %.2e at tau %.2e'%(dz[i],op.tau[i]),'cond %.1e'%np.linalg.cond(AA),[('%.2g'%l,'%.2e'%np.abs(S.residual(g+l*dz,j,b,op,sk)[0]).max()) for l in (lam,lam/4,lam/64,lam/4096)])
    g=g+lam*dz; R,AA,x=S.residual(g,j,b,op,sk)
