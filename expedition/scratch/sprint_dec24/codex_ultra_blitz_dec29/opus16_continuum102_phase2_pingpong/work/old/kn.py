import os
for _v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[_v]="1"
import numpy as np, math, sys, time
class Basis:
    """Fourier collocation on s in (0,pi/2), staggered; first letter parity at the pole, second at the equator."""
    def __init__(b,n):
        b.n=n; b.s=s=(np.arange(n)+.5)*math.pi/2/n
        k=np.arange(n); S=s[:,None]
        b.B={'EE':np.cos(2*k*S),'EO':np.cos((2*k+1)*S),'OO':np.sin(2*(k+1)*S),'OE':np.sin((2*k+1)*S)}
        b.I={t:np.linalg.inv(m) for t,m in b.B.items()}
        dB={'EE':-2*k*np.sin(2*k*S),'EO':-(2*k+1)*np.sin((2*k+1)*S),'OO':2*(k+1)*np.cos(2*(k+1)*S),'OE':(2*k+1)*np.cos((2*k+1)*S)}
        b.D={t:dB[t]@b.I[t] for t in dB}
        x=k/n; sig=np.exp(-36*x**24)
        low=np.exp(-(x/.45)**12); b.G={t:b.B[t]@(low[:,None]*b.I[t]) for t in b.B}      # smooth part, for the error estimate
        b.F={t:b.B[t]@(sig[:,None]*b.I[t]) for t in b.B}
    def at(b,t,s):
        k=np.arange(b.n); S=np.asarray(s)[:,None]
        return {'EE':lambda:np.cos(2*k*S),'EO':lambda:np.cos((2*k+1)*S),'OO':lambda:np.sin(2*(k+1)*S),'OE':lambda:np.sin((2*k+1)*S)}[t]()@b.I[t]

FIELDS=('v','L','m','A','Y','Z','vn','Ln','a','y','b','p')  # p=dm/dTheta evolved with the momentum constraint; v=ln(g_ff/sin^2), L=ln(w), W=sin*w, m=ln M (per unit label angle)
PAR=dict(v='EE',L='EE',m='EE',A='EE',Y='EO',Z='EO',vn='EE',Ln='EE',a='EE',y='EO',b='EO',p='OO')

class Interior:
    def __init__(I,n,a,Q,Ec):
        I.n,I.a0,I.Q,I.Ec=n,a,Q,Ec; I.B=Basis(n); I.w=math.sqrt(2/(3*Ec)) if Ec else 0.
        I.pre=None; I.ninv=0; I.Th=I.B.s.copy(); I.j=6*a; I.start()
        I.nrhs=0
    # ---- wall clock: d = signed phase distance from the integer phase P, phase = P + d
    def clock(I,d):
        """d is phi in GR mode, else phase minus the nearest integer"""
        if not I.Ec: return 2*d*d/3,-d,0.
        x=math.pi*d; E=I.Ec*math.sin(x)**2; return E,-math.sin(2*x)/(2*I.w),E/I.Ec
    # ---- geometry helpers
    def setmap(I,Th):
        B=I.B; I.Th=Th; I.sn=np.sin(Th); I.c=np.cos(Th); I.q=I.sn**2
        s=B.s; I.Ts=1+B.D['OO']@(Th-s)
        I.D={t:B.D[t]/I.Ts[:,None] for t in B.D}
        I.D2=I.D['OO']@I.D['EE']; I.cot=I.c/I.sn
    def start(I):
        a,Q,n=I.a0,I.Q,I.n; I.setmap(I.B.s.copy()); D,c,sn,q=I.D,I.c,I.sn,I.q
        def res(r):
            rp=D['EE']@r; S=r*r+a*a*c*c; Dl=2*r-r*r-a*a-Q*Q; G=Dl-rp**2; F=np.sqrt(S*G)
            Fr=(2*r*G+S*(2-2*r))/(2*F); Fp=-S*rp/F
            return D['OO']@Fp+I.cot*Fp-Fr
        r=np.full(n,(3+math.sqrt(9-8*(a*a+Q*Q)))/4)-.05*a*a*math.sqrt(1-a*a-Q*Q)
        for _ in range(30):
            Jm=np.empty((n,n)); h=1e-30
            rc=r.astype(complex)
            for k in range(n):
                rc[k]+=1j*h; Jm[:,k]=res(rc).imag/h; rc[k]=r[k]
            dr=np.linalg.solve(Jm,-res(r)); r=r+dr
            if abs(dr).max()<1e-13: break
        I.r0=r; rp=D['EE']@r; S=r*r+a*a*c*c; Dl=2*r-r*r-a*a-Q*Q
        nr=-Dl/np.sqrt(S*(Dl-rp**2)); nt=rp*nr/Dl
        P=(r*r+a*a)**2+Dl*a*a*q; X=P/S; Sr,St=2*r,-2*a*a*c*sn; qt=2*sn*c
        Pr=4*r*(r*r+a*a)+(2-2*r)*a*a*q; Pt=Dl*a*a*qt
        lnX=lambda dr_,dt_: dr_*(Pr/P-Sr/S)+dt_*(Pt/P-St/S)
        y={}; y['v']=np.log(X); y['L']=.5*np.log(Dl); y['m']=.5*np.log(S*(1-rp**2/Dl))
        y['vn']=lnX(nr,nt)+2*I.cot*nt; y['Ln']=nr*(1-r)/Dl+I.cot*nt        # sin*w, w=sqrt(D): normal derivative of ln W, ln(g_ff)
        y['A']=Q*a*r/S                                                      # A_phi=q A
        An=nr*(Q*a/S-Q*a*r*Sr/S**2)-nt*Q*a*r*St/S**2
        y['a']=An+2*I.cot*nt*y['A']
        y['Y']=-Q*c*a*a/S; psr=Q*c*a*a*q*Sr/S**2
        pst=-Q*(-sn)*(1+a*a*q/S)-Q*c*a*a*(qt/S-q*St/S**2)
        y['y']=(nr*psr+nt*pst)/q
        # dragging Om=g_zf/g_ff, chi = e^{2U}/W * (Om_n, Om_s)
        N0=-a*(2*r-Q*Q); Om=N0/P; Or=-2*a/P-N0*Pr/P**2; Ot=-N0*Pt/P**2
        w=np.sqrt(Dl); M=np.exp(y['m'])
        chis=X*X*q*q/(sn*w)*(nr*Or+nt*Ot); chin=X*X*q*q/(sn*w)*(rp*Or+Ot)/M
        g=chis*M/sn**3; y['b']=chin/q**2
        fY=Q+2*c*y['Y']+sn*(D['EO']@y['Y'])
        I.sgn=np.sign(g[0]) if a else 1.; 
        I._g0=g; I._fY=fY; I._bs=chin/q**2
        # Z from 4cZ+sin Z' = g - j - 4 A fY ; j fixed by J
        I.j=6*a*(1 if g.sum()>0 else -1)
        y['Z']=np.linalg.solve(4*np.diag(c)+sn[:,None]*D['EO'],g-I.j-4*y['A']*fY)
        y['p']=I.D['EE']@y['m']; I.y=np.array([y[k] for k in FIELDS])
    def aux(I,Yv):
        v,L,m,A,Yy,Z,vn,Ln,a,y,b,p=Yv; D,c,sn=I.D,I.c,I.sn
        fA=2*c*A+sn*(D['EE']@A); fY=I.Q+2*c*Yy+sn*(D['EO']@Yy); g=I.j+4*c*Z+sn*(D['EO']@Z)+4*A*fY
        return fA,fY,g
    def parts(I,d,Yv):
        v,L,m,A,Yy,Z,vn,Ln,a,y,b,p=Yv; q=I.q; E,K,sh=I.clock(d); fA,fY,g=I.aux(Yv)
        iX=np.exp(-v); iM2=np.exp(-2*m)
        e_s=iX*(fA**2+fY**2)*iM2; e_n=iX*q*(a*a+y*y); t_s=iX*iX*q*g*g*iM2; t_n=iX*iX*q*q*b*b
        sig=(K-Ln)**2+.5*Ln**2+.5*(vn-Ln)**2+.5*t_s-K*K/3
        return E,K,sh,fA,fY,g,iX,iM2,e_s,e_n,t_s,t_n,sig
    def lapse(I,Yv,iM2,src):
        """-(1/(M W)) (W N'/M)' + src N = 1, dense collocation; a stored inverse is refined until the residual is at rounding level"""
        dl=I.D['EE']@Yv[1]-Yv[11]; h=I.cot+dl; pot=src/iM2; De=I.D['EE']; Do=I.D['OO']
        P=I.pre
        if P is not None and P[0] is I.Th:
            _,G,N=P; best=1e99; f=1/iM2
            for it in range(9):
                dN=De@N; r=f-(pot*N-Do@dN-h*dN); c=G@r; e=np.max(np.abs(c/N))
                N=N+c
                if e<1e-12: I.pre=(P[0],G,N); return N
                if e>.3*best or e>.5: 
                    if e<3e-11: I.pre=(P[0],G,N); return N
                    break
                best=e
        A=-(I.D2+h[:,None]*De); A[np.diag_indices(I.n)]+=pot
        G=np.linalg.inv(A); N=G@(1/iM2)
        for _ in range(2): dN=De@N; N=N+G@(1/iM2-(pot*N-Do@dN-h*dN))
        I.pre=(I.Th,G,N); I.ninv+=1
        return N
    def rhs(I,d,Yv):
        """derivative with respect to phi (phi = pi/w * phase)"""
        I.nrhs+=1
        v,L,m,A,Yy,Z,vn,Ln,a,y,b,p=Yv; q,c,sn,D=I.q,I.c,I.sn,I.D
        E,K,sh,fA,fY,g,iX,iM2,e_s,e_n,t_s,t_n,sig=I.parts(d,Yv)
        N=I.lapse(Yv,iM2,sig+E/2+e_s+e_n); lN=np.log(N); wall=4*sh/3-N*E*sh
        De=D['EE']; Np=De@N; Lp=De@L; k=Np/N+Lp-p; vp=De@v; NM=N*iM2
        G=2*c+sn*vp; H=c+sn*Lp; kl=Np/N-p
        # (1/sin)(W-type flux)' 
        dvn=-N*K*vn+NM*((D['EO']@G)+G*k)/sn+N*(t_s-t_n+2*(e_s-e_n))+wall
        dLn=-N*K*Ln+NM*((D['EO']@H)/sn+H/sn*Lp+H/sn*kl)+wall
        da=-N*(K-vn)*a+NM*((D['EO']@fA)+fA*(k-vp))/sn-N*iX*(g*fY*iM2-q*b*y)
        dy=-N*(K-vn)*y+NM*((D['EE']@fY)+fY*(k-vp))/sn+N*iX*(g*fA*iM2-q*b*a)
        db=-N*(K-2*vn)*b+NM*((D['EE']@g)+g*(k-2*vp))/sn
        I.N=N
        Lnp=I.cot*(K-Ln-.5*vn)+Lp*(K-1.5*Ln)-.5*(vn-Ln)*(vp-Lp)-.5*iX*iX*q*sn*g*b-2*iX*sn*(fA*a+fY*y)      # Ln' from the momentum constraint
        dp=Np*(K-Ln)-N*Lnp
        return np.array([N*vn,N*Ln,N*(K-Ln),N*a,N*y,N*(b-4*A*y),dvn,dLn,da,dy,db,dp])
    def constraints(I,d,Yv):
        v,L,m,A,Yy,Z,vn,Ln,a,y,b,p=Yv; q,c,sn,D=I.q,I.c,I.sn,I.D; De=D['EE']
        E,K,sh,fA,fY,g,iX,iM2,e_s,e_n,t_s,t_n,sig=I.parts(d,Yv)
        Lp=De@L; vp=De@v; H=c+sn*Lp; G=2*c+sn*vp
        Wss=iM2*((D['EO']@H)/sn+H/sn*(Lp-De@m))
        R3=-2*Wss+.5*iM2*G/sn*(2*Lp-vp)-.5*t_n
        ham=R3+E-sig-2*(e_s+e_n); hs=abs(R3)+E+sig+2*(e_s+e_n)
        lh=I.cot+Lp; Up=2*I.cot+vp; iM=np.sqrt(iM2)
        T=[-(De@Ln),(K-Ln)*lh-.5*Ln*lh-.5*(vn-Ln)*(Up-lh),-.5*iX*iX*q*sn*g*b,-2*iX*sn*(fA*a+fY*y)]
        T=[t*iM for t in T]; mom=sum(T)
        return ham,hs,mom,sum(abs(t) for t in T),R3
if __name__=="__main__":
    for a,Q in ((.6,0.),(.3,.5),(.9,.2),(0.,.5)):
        for n in (24,40):
            I=Interior(n,a,Q,100.); h,hs,mo,ms,R=I.constraints(0. if False else 0.,I.y)
            print(a,Q,n,'ham',abs(h).max(),'mom',abs(mo).max(),'momscale',ms.max(), 'g-check b',)
