s=open('evo.py').read()
a=s.index("        N=I.N; g2=1."); b=s.index("        # integral of monitor")
s=s[:a]+'''        d=R.d; E_,K_,sh,fA,fY,g,iX,iM2,e_s,e_n,t_s,t_n,sig=I.parts(d,Y); q=I.q
        H=1/np.sqrt(E_+sig+2*(e_s+e_n)+abs(t_n)); iM=np.sqrt(iM2); De=B.D['EE']
        lg=[Y[0],Y[1],Y[2],np.log(I.N),np.log(H)]
        nf=[Y[6]*H,Y[7]*H,iX*q*g*iM*H*(I.c if 0 else 1.),I.c*iX*q*Y[10]*H]
        x5=np.sqrt(iX)*H
        if I.Q: nf+=[x5*I.c*fA*iM,x5*fY*iM,x5*I.sn**2*Y[8],x5*I.c*q*Y[9]]
        # exponents of the fields in logs count R.amp, the bounded shear and wave fields count R.bmp
        g2=R.amp*sum((De@f)**2 for f in lg)+R.bmp*sum((De@f)**2 for f in nf)
        m=np.sqrt(.3+I.Ts**2+g2)
        nk=int(R.smo*n); ker=np.exp(-(np.arange(n)/nk)**2)
        co=B.I['EE']@m; m=np.maximum(B.B['EE']@(ker*co),.25*m.mean())
        co=B.I['EE']@m; co=co*ker
        if (B.B['EE']@co).min()<=0: return False
'''+s[b:]
s=s.replace("def __init__(R,I,tol=1e-8,remap=True,amp=1.): R","def __init__(R,I,tol=1e-8,remap=True,amp=.03,bmp=4.,smo=.12): R.bmp,R.smo=bmp,smo; R")
s=s.replace("t=t0; Y=R.Y; k1=f(t,Y)","t=t0; Y=R.Y; R.d=dd(t)[0]; k1=f(t,Y)").replace("R.Y=Y; R.t=t\n","R.Y=Y; R.t=t; R.d=dd(t)[0]\n")
s=s.replace("if dev<1.3 and","if dev<1.25 and").replace("R.steps-R.lastmap>=10","R.steps-R.lastmap>=R.every").replace("R.lastmap=0","R.lastmap=0; R.every=5")
s=s.replace("""        ker=np.exp(-(np.arange(n)*2/(n*.18))**2); co=B.I['EE']@m; m=np.maximum(B.B['EE']@(ker*co),.2*m.mean())
        co=B.I['EE']@m; co*=ker\n""","")
open('evo.py','w').write(s)
