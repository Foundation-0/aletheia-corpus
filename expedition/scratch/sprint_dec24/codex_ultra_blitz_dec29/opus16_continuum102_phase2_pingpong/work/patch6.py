s=open('kn.py').read()
s=s.replace("'a','y','b')      #","'a','y','b','p')  # p=dm/dTheta evolved with the momentum constraint;")
s=s.replace("y='EO',b='EO')","y='EO',b='EO',p='OO')")
s=s.replace("I.y=np.array([y[k] for k in FIELDS])","y['p']=I.D['EE']@y['m']; I.y=np.array([y[k] for k in FIELDS])")
s=s.replace("v,L,m,A,Yy,Z,vn,Ln,a,y,b=Yv","v,L,m,A,Yy,Z,vn,Ln,a,y,b,p=Yv")
s=s.replace("dl=I.D['EE']@(Yv[1]-Yv[2])","dl=I.D['EE']@Yv[1]-Yv[11]")
s=s.replace("De=D['EE']; k=De@(lN+L-m); vp=De@v;","De=D['EE']; Np=De@N; Lp=De@L; k=Np/N+Lp-p; vp=De@v;")
s=s.replace("H=c+sn*(De@L); kl=De@(lN-m)","H=c+sn*Lp; kl=Np/N-p").replace("H/sn*(De@L)+H/sn*kl","H/sn*Lp+H/sn*kl")
s=s.replace("        I.N=N\n        return np.array([N*vn,N*Ln,N*(K-Ln),N*a,N*y,N*(b-4*A*y),dvn,dLn,da,dy,db])","""        I.N=N
        Lnp=I.cot*(K-Ln-.5*vn)+Lp*(K-1.5*Ln)-.5*(vn-Ln)*(vp-Lp)-.5*iX*iX*q*sn*g*b-2*iX*sn*(fA*a+fY*y)      # Ln' from the momentum constraint
        dp=Np*(K-Ln)-N*Lnp
        return np.array([N*vn,N*Ln,N*(K-Ln),N*a,N*y,N*(b-4*A*y),dvn,dLn,da,dy,db,dp])""")
open('kn.py','w').write(s)
s=open('evo.py').read()
s=s.replace("v,L,m,A,Yy,Z,vn,Ln,a,y,b=Y","v,L,m,A,Yy,Z,vn,Ln,a,y,b,p=Y").replace("R.Y=np.array([(PE if PAR[k_]=='EE' else PQ)@Y[j] for j,k_ in enumerate(FIELDS)])","R.Y=np.array([{'EE':PE,'EO':PQ,'OO':PO}[PAR[k_]]@Y[j] for j,k_ in enumerate(FIELDS)])").replace("        PE=B.at('EE',x)","        PE=B.at('EE',x); PO=B.at('OO',x)")
open('evo.py','w').write(s)
for f in ('t9.py','late.py'):
    s=open(f).read()
    s=s.replace("Y=z['Y']; n=Y.shape[1]","Y=z['Y']; n=Y.shape[1]").replace("I.setmap(z['Th']); return","I.setmap(z['Th'])\n    if len(Y)==11: Y=np.vstack([Y,(I.D['EE']@Y[2])[None]])\n    return")
    s=s.replace("Y=np.array([B0.at(PAR[k],B.s)@z['Y'][i] for i,k in enumerate(FIELDS)])","Y=np.array([B0.at(PAR[k],B.s)@z['Y'][i] for i,k in enumerate(FIELDS[:11])]); Y=np.vstack([Y,(I.D['EE']@Y[2])[None]])")
    open(f,'w').write(s)
