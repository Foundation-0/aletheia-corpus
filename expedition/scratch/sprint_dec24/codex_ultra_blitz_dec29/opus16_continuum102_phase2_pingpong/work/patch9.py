s=open('kn.py').read()
s=s.replace("        # Ln' from the momentum constraint\n","""        if I.lam:                                              # damping of the Hamiltonian constraint
            WW=iM2*(Hp+H*(Lp-p))/sn; hs=E+sig+2*(e_s+e_n)+t_n
            Ch=-2*WW+.5*iM2*G/sn*(2*Lp-vp)-.5*t_n+E-sig-2*(e_s+e_n); r=np.sqrt(hs)
            dLn=dLn-I.lam*N*Ch*(2*K-4*Ln+vn)/r; dvn=dvn-I.lam*N*Ch*(Ln-vn)/r
        # Ln' from the momentum constraint
""",1).replace("I.pre=None; I.ninv=0;","I.pre=None; I.ninv=0; I.lam=0.;",1)
open('kn.py','w').write(s)
s=open('late.py').read()
s=s.replace("    last=math.log(10); I.rhs(-.1,Y)","    I.lam=arg('lam',0.); last=math.log(10)\n    if 'd' in z: last=-math.log(-float(z['d']))\n    d0=-math.exp(-last); I.rhs(d0,Y)").replace("R.d=-.1","R.d=d0").replace("I.rhs(-.1,R.Y)","I.rhs(d0,R.Y)").replace("    for k in (1.5,2,","    for k in [k for k in (1.5,2,").replace(",15,18):",",15,18) if k*math.log(10)>last+.01]:")
s=s.replace("3.5,4,5,6,8,10,12","3.5,4,5,6,7,8,9,10,11,12,13,14").replace("14,15,18) if","14,15,16,17,18) if")
open('late.py','w').write(s)
