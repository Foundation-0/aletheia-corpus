from kn import *
C=[0,1/5,3/10,4/5,8/9,1,1]
AT=[[],[1/5],[3/40,9/40],[44/45,-56/15,32/9],[19372/6561,-25360/2187,64448/6561,-212/729],[9017/3168,-355/33,46732/5247,49/176,-5103/18656],[35/384,0,500/1113,125/192,-2187/6784,11/84]]
ER=[71/57600,0,-71/16695,71/1920,-17253/339200,22/525,-1/40]
def scales(I,d,Y):
    """error scale: 1 for logarithms; the local size of the curvature budget for the frame fields"""
    E,K,sh,iM2,e_s,e_n,t_s,t_n,sig=I.parts(d,Y); r=np.sqrt(E+sig+2*(e_s+e_n)+t_n); s=np.ones(Y.shape); sn=I.sn
    s[3]=1/I.Ts; s[4]=s[5]=s[10]=s[11]=r; cap=lambda j,x: np.minimum(x,np.abs(Y[j]).max()+1e-300)
    s[6]=cap(6,r/sn**2); s[7]=cap(7,r/sn); s[8]=cap(8,r/sn); s[9]=cap(9,r/sn)
    for j in range(6,12):
        if not Y[j].any(): s[j]=1.
    return s
class Run:
    """time variable tau: phi=phi0+..., generic map phi(tau)"""
    def __init__(R,I,tol=1e-8,remap=True,amp=.03,bmp=4.,smo=.12): R.bmp,R.smo=bmp,smo; R.cfl=1.8; R.mapk=.2; R.I,R.Y,R.tol,R.h,R.remap,R.amp=I,I.y,tol,1e-3,remap,amp; R.steps=0; R.rej=0; R.lastmap=0; R.every=10
    def go(R,mode,t0,t1,maxsteps=10**9,cb=None,wall=1e9):
        """mode 'gr': t=phi. mode 'p': t=phase-P.  mode 'l': d=-exp(-t) (time counted to the integer phase)"""
        I=R.I
        if mode=='gr': dd=lambda t:(t,1.)
        elif mode=='p': dd=lambda t:(t,math.pi/I.w)
        elif mode=='l': dd=lambda t:(-math.exp(-t),math.exp(-t)*math.pi/I.w)
        elif mode=='u': dd=lambda t:(math.exp(t),math.exp(t)*math.pi/I.w)
        def f(t,Y):
            d,jac=dd(t); return jac*I.rhs(d,Y)
        t=t0; Y=R.Y; R.d=dd(t)[0]; k1=f(t,Y); T0=time.time(); n=0
        while t<t1-1e-14*max(1,abs(t1)) and n<maxsteps and time.time()-T0<wall:
            # classical fourth order, error estimate h (k4 - k5)/10, step also limited by the shortest wave on the grid
            cap=R.cfl/(2*I.n*(I.N*np.exp(-Y[2])/I.Ts).max()*dd(t)[1]); h=min(R.h,cap,t1-t)
            k2=f(t+h/2,Y+h/2*k1); k3=f(t+h/2,Y+h/2*k2); k4=f(t+h,Y+h*k3); Yi=Y+h/6*(k1+2*k2+2*k3+k4); k5=f(t+h,Yi); er=h/10*(k4-k5); er=np.array([I.B.G[PAR[k]]@er[j] for j,k in enumerate(FIELDS)])
            e=np.sqrt(np.mean((er/scales(I,dd(t+h)[0],Yi))**2,axis=1)).max()/R.tol
            if not np.isfinite(e): R.h=h/4; R.rej+=1
            elif e>1: R.h=h*max(.2,.9*e**-.25); R.rej+=1
            else:
                t+=h; n+=1; R.steps+=1; Y=np.array([I.B.F[PAR[k]]@Yi[j] for j,k in enumerate(FIELDS)])
                if h>=R.h or e>.1: R.h=h*min(3,.9*max(e,1e-10)**-.25)
                R.Y=Y; R.t=t; R.d=dd(t)[0]
                if R.remap and R.steps-R.lastmap>=R.every:
                    if R.adapt(): Y=R.Y
                    R.lastmap=R.steps
                k1=f(t,Y) if R.steps==R.lastmap or 1 else k5
                if cb: cb(R,t,dd(t)[0])
            if R.h<1e-13*max(1,abs(t)): print('step collapse',t); break
        R.t=t; return t
    def adapt(R):
        I=R.I; B=I.B; Y=R.Y; s=B.s; n=I.n
        d=R.d; E_,K_,sh,iM2,e_s,e_n,t_s,t_n,sig=I.parts(d,Y); q=I.q; sn=I.sn
        H=1/np.sqrt(E_+sig+2*(e_s+e_n)+t_n); De=B.D['EE']
        lg=[Y[0],Y[1],Y[2],np.log(I.N),np.log(H)]
        nf=[Y[4]*H,Y[5]*H,q*I.c*Y[7]*H,I.c*q*Y[6]*H]
        if I.Q: nf+=[I.c*Y[10]*H,Y[11]*H,q*Y[8]*H,I.c*q*Y[9]*H]
        # exponents of the fields in logs count R.amp, the bounded shear and wave fields count R.bmp
        g2=R.amp*sum((De@f)**2 for f in lg)+R.bmp*sum((De@f)**2 for f in nf)
        m=np.sqrt(.3+I.Ts**2+g2)
        nk=int(R.smo*n); ker=np.exp(-(np.arange(n)/nk)**2)
        co=B.I['EE']@m; m=np.maximum(B.B['EE']@(ker*co),.25*m.mean())
        co=B.I['EE']@m; co=co*ker
        if (B.B['EE']@co).min()<=0: return False
        # integral of monitor: new s-coordinate sigma(s)
        k=np.arange(1,n); integ=lambda x: x+ (np.sin(2*k*np.asarray(x)[:,None])@(co[1:]/(2*k)))/co[0]
        dens=lambda x: 1+np.cos(2*k*np.asarray(x)[:,None])@(co[1:]/co[0])
        dev=(m/m.mean()).max()
        if dev<1.3 and (m/m.mean()).min()>.75: return False
        # full equidistribution is sigma(s); relax
        r=.5
        x=s.copy()
        for _ in range(60):
            dx=(( 1-r)*x+r*integ(x)-s)/((1-r)+r*dens(x)); x-=np.clip(dx,-.05,.05)
            if abs(dx).max()<1e-14: break
        # new map: composition, then only its smooth part is kept; the old map is inverted by Newton steps
        old=B.I['OO']@(I.Th-s); kk=2*np.arange(1,n+1)
        co=B.I['OO']@(x+np.sin(kk*x[:,None])@old-s); co=co*np.exp(-(np.arange(n)/(R.mapk*n))**4)
        Th=s+B.B['OO']@co; Ts=1+np.cos(kk*s[:,None])@(kk*co)
        if Ts.min()<.05*min(1,I.Ts.min()*4) or np.any(np.diff(Th)<=0) or Th[0]<=0: R.bad=getattr(R,'bad',0)+1; return False
        for _ in range(60):
            dx=(x+np.sin(kk*x[:,None])@old-Th)/(1+np.cos(kk*x[:,None])@(kk*old)); x=np.clip(x-np.clip(dx,-.02,.02),1e-9,math.pi/2-1e-9)
            if abs(dx).max()<1e-14: break
        if abs(dx).max()>1e-11: R.bad=getattr(R,'bad',0)+1; return False
        PE=B.at('EE',x); PO=B.at('OO',x); PQ=B.at('EO',x)
        R.Y=np.array([{'EE':PE,'EO':PQ,'OO':PO}[PAR[k_]]@Y[j] for j,k_ in enumerate(FIELDS)]); I.setmap(Th); R.nmap=getattr(R,'nmap',0)+1
        return True
def diag(I,d,Y):
    """constraint errors and the largest curvatures on a slice"""
    v,L,m,p,vn,Ln,b,g,a,y,u,f=Y; h,hs,mo,pe,R3=I.constraints(d,Y); q,c,sn,D=I.q,I.c,I.sn,I.D; De=D['EE']
    E,K,sh,iM2,e_s,e_n,t_s,t_n,sig=I.parts(d,Y); iM=np.sqrt(iM2); mp=De@m
    Lp=De@L; vp=De@v; H=c+sn*Lp; G=2*c+sn*vp
    lapU=iM2*(D['EO']@G+G*(Lp-mp))/sn; lapW=iM2*(D['EO']@H+H*(Lp-mp))/sn
    Rff=-.5*lapU+.5*t_n; Rpp=-lapW-Rff; Rss=R3-Rff-Rpp
    Rfp=-.5*iM*(4*c*sn*b+q*(D['EO']@b+b*vp)); ric=np.sqrt(Rff**2+Rpp**2+Rss**2+2*Rfp**2)
    # magnetic part of the Weyl tensor = symmetrized curl of the extrinsic curvature; frame (s, f, t)
    k1,k2,ks,k3=.5*vn,Ln-.5*vn,K-Ln,.5*sn*g; l3=.5*q*b; dif=iM*(sn*vp-(sn*Lp-sn*vp*.5+0*c)*1.)
    w=math.pi/2/I.n; ds=np.exp(m)*I.Ts; circ=np.exp(v/2)*sn; lig=e_s+e_n; Qt,Jt,Ja=I.charges(Y)
    return dict(ham=(abs(h)/hs).max(),mom=(abs(mo)/hs).max(),pdef=abs(pe).max(),s2=sig.max(),ric=ric.max(),light=lig.max(),tw=(.5*t_s/(sig+2*lig)).max(),E=E,K=K,
        area=np.sum(ds*circ)*w,length=np.sum(ds)*w,cmax=circ.max(),Q=Qt,J=Jt,Jabs=Ja,ricloc=np.sum(ds*circ*ric)*w,ithric=int(ric.argmax()),_ric=ric,_sig=sig,_lig=lig,_circ=circ,_ds=ds,_R=(Rss,Rff,Rpp,Rfp),_tw=.5*t_s/(sig+2*lig))
