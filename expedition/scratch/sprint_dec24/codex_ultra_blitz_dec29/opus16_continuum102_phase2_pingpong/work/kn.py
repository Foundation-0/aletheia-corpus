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

# v=ln(g_ff/sin^2), L=ln w with W=sin*w, m=ln M (slice metric M^2 dTh^2), p=dm/dTh, vn and Ln normal derivatives,
# twist (b,g) and light (a,y | u,f) in the orthonormal frame with their powers of sin removed
FIELDS=('v','L','m','p','vn','Ln','b','g','a','y','u','f')
PAR=dict(v='EE',L='EE',m='EE',p='OO',vn='EE',Ln='EE',b='EO',g='EE',a='EE',y='EO',u='EO',f='EE')

class Interior:
    def __init__(I,n,a,Q,Ec):
        I.n,I.a0,I.Q,I.Ec=n,a,Q,Ec; I.B=Basis(n); I.w=math.sqrt(2/(3*Ec)) if Ec else 0.
        I.pre=None; I.ninv=0; I.lam=0.; I.Th=I.B.s.copy(); I.j=6*a; I.start()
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
        fA=2*c*y['A']+sn*(D['EE']@y['A']); X=np.exp(y['v']); M=np.exp(y['m']); r=np.sqrt(X)
        z=dict(v=y['v'],L=y['L'],m=y['m'],p=D['EE']@y['m'],vn=y['vn'],Ln=y['Ln'],b=y['b']/X,g=g/X/M,a=y['a']/r,y=y['y']/r,u=fA/r/M,f=fY/r/M)
        I.y=np.array([z[k] for k in FIELDS])
    def parts(I,d,Yv):
        v,L,m,p,vn,Ln,b,g,a,y,u,f=Yv; q=I.q; E,K,sh=I.clock(d)
        e_s=u*u+f*f; e_n=q*(a*a+y*y); t_s=q*g*g; t_n=(q*b)**2
        sig=(K-Ln)**2+.5*Ln**2+.5*(vn-Ln)**2+.5*t_s-K*K/3
        return E,K,sh,np.exp(-2*m),e_s,e_n,t_s,t_n,sig
    def charges(I,Yv):
        """total charge and spin from the fields; the solver does not impose them"""
        v,L,m,p,vn,Ln,b,g,a,y,u,f=Yv; h=I.B.s[0]*2; M=np.exp(m); r=np.exp(v/2); sn=I.sn
        fA,fY,G=u*r*M*sn,f*r*M*sn,g*r*r*M*sn**3
        k=2*np.arange(I.n)+1; co=I.B.I['OE']@(fA*I.Ts); phi=((1-np.cos(k*I.B.s[:,None]))@(co/k))
        S=lambda x:(I.B.I['OE']@(x*I.Ts))@(1/k)
        return S(fY),S(G-4*phi*fY)/4,np.sum((abs(G)+4*abs(phi*fY))*I.Ts)*h/4
    def lapse(I,Yv,iM2,src):
        """-(1/(M W)) (W N'/M)' + src N = 1, dense collocation; a stored inverse is refined until the residual is at rounding level"""
        dl=I.D['EE']@Yv[1]-Yv[3]; h=I.cot+dl; pot=src/iM2; De=I.D['EE']; Do=I.D['OO']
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
        v,L,m,p,vn,Ln,b,g,a,y,u,f=Yv; q,c,sn,D=I.q,I.c,I.sn,I.D
        E,K,sh,iM2,e_s,e_n,t_s,t_n,sig=I.parts(d,Yv); De,Dq=D['EE'],D['EO']
        N=I.lapse(Yv,iM2,sig+E/2+e_s+e_n); I.N=N; wall=4*sh/3-N*E*sh
        NP=De@np.array([N,v,L,g,f,a]).T; Np,vp,Lp,gp,fp,ap=NP.T; NQ=Dq@np.array([2*c+sn*vp,c+sn*Lp,b,u,y]).T; Gp,Hp,bp,up,yp=NQ.T
        n1=Np/N; iM=np.sqrt(iM2); NM=N*iM2; Ni=N*iM; k=n1+Lp-p; G=2*c+sn*vp; H=c+sn*Lp; kp=K-Ln; h=.5*vp
        dvn=-N*K*vn+NM*(Gp+G*k)/sn+N*(t_s-t_n+2*(e_s-e_n))+wall
        dLn=-N*K*Ln+NM*(Hp+H*k)/sn+wall
        if I.lam:                                              # damping of the Hamiltonian constraint
            WW=iM2*(Hp+H*(Lp-p))/sn; hs=E+sig+2*(e_s+e_n)+t_n
            Ch=-2*WW+.5*iM2*G/sn*(2*Lp-vp)-.5*t_n+E-sig-2*(e_s+e_n); r=np.sqrt(hs)
            dLn=dLn-I.lam*N*Ch*(2*K-4*Ln+vn)/r; dvn=dvn-I.lam*N*Ch*(Ln-vn)/r
        # Ln' from the momentum constraint
        Lnp=I.cot*(K-Ln-.5*vn)+Lp*(K-1.5*Ln)-.5*(vn-Ln)*(vp-Lp)-np.exp(m)*sn*(.5*q*g*b+2*(u*a+f*y))
        dp=Np*kp-N*Lnp
        db=-N*(K-vn)*b+Ni*(gp+g*(n1+Lp-vp))/sn
        dg=-N*(vn+kp)*g+Ni*(4*c*b+sn*(bp+b*(n1+vp)))-4*N*(u*y-a*f)
        da=-N*(K-.5*vn)*a+Ni*(up+u*(n1+Lp-h))/sn-N*(g*f-q*b*y)
        dy=-N*(K-.5*vn)*y+Ni*(fp+f*(n1+Lp-h))/sn+N*(g*u-q*b*a)
        du=-N*(.5*vn+kp)*u+Ni*(2*c*a+sn*(ap+a*(n1+h)))
        df=-N*(.5*vn+kp)*f+Ni*(2*c*y+sn*(yp+y*(n1+h)))
        return np.array([N*vn,N*Ln,N*kp,dp,dvn,dLn,db,dg,da,dy,du,df])
    def constraints(I,d,Yv):
        """Hamiltonian and momentum constraint errors, their scale, and the scalar curvature of the slice"""
        v,L,m,p,vn,Ln,b,g,a,y,u,f=Yv; q,c,sn,D=I.q,I.c,I.sn,I.D; De=D['EE']
        E,K,sh,iM2,e_s,e_n,t_s,t_n,sig=I.parts(d,Yv); mp=De@m
        Lp=De@L; vp=De@v; H=c+sn*Lp; G=2*c+sn*vp
        Wss=iM2*(D['EO']@H+H*(Lp-mp))/sn
        R3=-2*Wss+.5*iM2*G/sn*(2*Lp-vp)-.5*t_n
        ham=R3+E-sig-2*(e_s+e_n); hs=abs(R3)+E+sig+2*(e_s+e_n)
        mom=(-(De@Ln)+I.cot*(K-Ln-.5*vn)+Lp*(K-1.5*Ln)-.5*(vn-Ln)*(vp-Lp))*np.sqrt(iM2)-sn*(.5*q*g*b+2*(u*a+f*y))
        return ham,hs,mom,(mp-p)*np.sqrt(iM2/hs),R3
if __name__=="__main__":
    for a,Q in ((.6,0.),(.3,.5),(.9,.2),(0.,.5)):
        for n in (24,48):
            I=Interior(n,a,Q,100.); h,hs,mo,ms,R=I.constraints(0.,I.y); C=I.charges(I.y); print(a,Q,n,'ham %.1e mom %.1e'%((abs(h)/hs).max(),(abs(mo)/hs).max()),'Q-Q0 %.1e J-J0 %.1e'%(abs(C[0])-Q,abs(C[1])-a))
