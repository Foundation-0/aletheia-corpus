s=open('kn.py').read()
a=s.index("FIELDS=("); b=s.index("class Interior"); 
s=s[:a]+'''# v=ln(g_ff/sin^2), L=ln w with W=sin*w, m=ln M (slice metric M^2 dTh^2), p=dm/dTh, vn and Ln normal derivatives,
# twist (b,g) and light (a,y | u,f) in the orthonormal frame with their powers of sin removed
FIELDS=('v','L','m','p','vn','Ln','b','g','a','y','u','f')
PAR=dict(v='EE',L='EE',m='EE',p='OO',vn='EE',Ln='EE',b='EO',g='EE',a='EE',y='EO',u='EO',f='EE')

'''+s[b:]
a=s.index("        # Z from 4cZ"); b=s.index("    def lapse(")
s=s[:a]+'''        fA=2*c*y['A']+sn*(D['EE']@y['A']); X=np.exp(y['v']); M=np.exp(y['m']); r=np.sqrt(X)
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
        return np.sum(fY*I.Ts)*h,np.sum((G-4*phi*fY)*I.Ts)*h/4,np.sum((abs(G)+4*abs(phi*fY))*I.Ts)*h/4
'''+s[b:]
s=s.replace("dl=I.D['EE']@Yv[1]-Yv[11]","dl=I.D['EE']@Yv[1]-Yv[3]")
a=s.index("    def rhs(I,d,Yv):")
s=s[:a]+'''    def rhs(I,d,Yv):
        """derivative with respect to phi (phi = pi/w * phase)"""
        I.nrhs+=1
        v,L,m,p,vn,Ln,b,g,a,y,u,f=Yv; q,c,sn,D=I.q,I.c,I.sn,I.D
        E,K,sh,iM2,e_s,e_n,t_s,t_n,sig=I.parts(d,Yv); De,Dq=D['EE'],D['EO']
        N=I.lapse(Yv,iM2,sig+E/2+e_s+e_n); I.N=N; wall=4*sh/3-N*E*sh
        NP=De@np.array([N,v,L,g,f,a]).T; Np,vp,Lp,gp,fp,ap=NP.T; NQ=Dq@np.array([2*c+sn*vp,c+sn*Lp,b,u,y]).T; Gp,Hp,bp,up,yp=NQ.T
        n1=Np/N; iM=np.sqrt(iM2); NM=N*iM2; Ni=N*iM; k=n1+Lp-p; G=2*c+sn*vp; H=c+sn*Lp; kp=K-Ln; h=.5*vp
        dvn=-N*K*vn+NM*(Gp+G*k)/sn+N*(t_s-t_n+2*(e_s-e_n))+wall
        dLn=-N*K*Ln+NM*(Hp+H*k)/sn+wall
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
'''
s=s.replace("I.y=np.array([y[k] for k in FIELDS])\n        fA","fA")
open('kn.py','w').write(s)
s=open('evo.py').read()
a=s.index("def scales("); b=s.index("class Run")
s=s[:a]+'''def scales(I,d,Y):
    """error scale: 1 for logarithms; the local size of the curvature budget for the frame fields"""
    E,K,sh,iM2,e_s,e_n,t_s,t_n,sig=I.parts(d,Y); r=np.sqrt(E+sig+2*(e_s+e_n)+t_n); s=np.ones(Y.shape); sn=I.sn
    s[3]=1/I.Ts; s[4]=s[5]=s[10]=s[11]=r; cap=lambda j,x: np.minimum(x,np.abs(Y[j]).max()+1e-300)
    s[6]=cap(6,r/sn**2); s[7]=cap(7,r/sn); s[8]=cap(8,r/sn); s[9]=cap(9,r/sn)
    for j in range(6,12):
        if not Y[j].any(): s[j]=1.
    return s
'''+s[b:]
s=s.replace("scales(I,Yi)","scales(I,dd(t+h)[0],Yi)")
a=s.index("        d=R.d; E_"); b=s.index("        # exponents of the fields")
s=s[:a]+'''        d=R.d; E_,K_,sh,iM2,e_s,e_n,t_s,t_n,sig=I.parts(d,Y); q=I.q; sn=I.sn
        H=1/np.sqrt(E_+sig+2*(e_s+e_n)+t_n); De=B.D['EE']
        lg=[Y[0],Y[1],Y[2],np.log(I.N),np.log(H)]
        nf=[Y[4]*H,Y[5]*H,q*I.c*Y[7]*H,I.c*q*Y[6]*H]
        if I.Q: nf+=[I.c*Y[10]*H,Y[11]*H,q*Y[8]*H,I.c*q*Y[9]*H]
'''+s[b:]
a=s.index("def diag("); s=s[:a]+'''def diag(I,d,Y):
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
'''
open('evo.py','w').write(s)
