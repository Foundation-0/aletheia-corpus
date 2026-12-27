import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S
cap,ratio,itmax=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3])
op=S.ops(); N,M=op.N,op.M; its=[0]
def newton(z,j,c,op,sk,old=None):
    R,A,x=S.residual(z,j,c,op,sk,old); nr=np.abs(R).max()
    for it in range(itmax):
        its[0]+=1
        if nr<1e-10: return z,x,nr
        dz=np.linalg.solve(A,-R)
        if nr<1e-6 and max(np.abs(dz[:N]).max(),np.abs(dz[N+M:]).max())<1e-10: return z,x,nr
        lam=min(1,cap/np.abs(dz[:N]).max(),4/np.abs(dz[N+M:2*N+M]).max())
        for _ in range(8):
            Rt,At,xt=S.residual(z+lam*dz,j,c,op,sk,old); nt=np.abs(Rt).max()
            if np.isfinite(nt) and nt<max(ratio*nr,1e-6): break
            lam*=.4
        z=z+lam*dz; R,A,x,nr=Rt,At,xt,nt
    raise S.CheckError('%.1e'%nr)
for h,a,w in ((10,20e-6,2e-7),(100,20e-6,2e-7),(10,.5e-6,5e-9)):
    c=S.make_case('LLZO',25,a,w,5e6,harden=h); j=1.3*S.floor_ccd(c); sk=S.skin_loads(c,op)
    z=None;A=c['A']*1e14;prev=None;fac=1e-2;t0=time.time();its[0]=0;st=0;msg=''
    while time.time()-t0<9:
        b=dict(c,A=A); g=S.start(j,b,op) if z is None else S.rescale((z,S.free_gradient(j,dict(c,A=prev)),N),j,b)
        try:
            z,x,nr=newton(g,j,b,op,sk); prev=A; st+=1
            if prev==c['A']: msg='DONE K=%.5g floorK=%.5g'%(math.sqrt(a)*op.kvec@x['p'],0); break
            fac=max(fac**1.5,1e-3); A=max(A*fac,c['A'])
        except S.CheckError as e:
            if prev is None: msg='nostart'; break
            fac=fac**.4; A=prev*fac
            if fac>.98: msg='tiny step at %.1e %s'%(A/c['A'],e); break
    print(sys.argv[1:],h,a,msg,'steps',st,'its',its[0],'t',round(time.time()-t0,2),'last %.1e'%(prev/c['A'] if prev else 0))
