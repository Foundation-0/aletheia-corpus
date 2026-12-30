s=open('evo.py').read()
a=s.index("        x=np.clip(x,1e-12"); b=s.index("        PE=B.at('EE',x)")
s=s[:a]+'''        # new map: composition, then only its smooth part is kept; the old map is inverted by Newton steps
        old=B.I['OO']@(I.Th-s); kk=2*np.arange(1,n+1)
        co=B.I['OO']@(x+np.sin(kk*x[:,None])@old-s); co=co*np.exp(-(np.arange(n)/(R.mapk*n))**4)
        Th=s+B.B['OO']@co; Ts=1+np.cos(kk*s[:,None])@(kk*co)
        if Ts.min()<.05*min(1,I.Ts.min()*4) or np.any(np.diff(Th)<=0) or Th[0]<=0: R.bad=getattr(R,'bad',0)+1; return False
        for _ in range(60):
            dx=(x+np.sin(kk*x[:,None])@old-Th)/(1+np.cos(kk*x[:,None])@(kk*old)); x=np.clip(x-np.clip(dx,-.02,.02),1e-9,math.pi/2-1e-9)
            if abs(dx).max()<1e-14: break
        if abs(dx).max()>1e-11: R.bad=getattr(R,'bad',0)+1; return False
'''+s[b:]
s=s.replace("R.cfl=1.8; R","R.cfl=1.8; R.mapk=.2; R")
open('evo.py','w').write(s)
t=open('t6.py').read().replace("R.cfl=arg('cfl',1.8);","R.cfl=arg('cfl',1.8); R.mapk=arg('mapk',.2);")
t=t.replace("minTs=%.1e'","minTs=%.1e maps %d bad %d'").replace("I.Ts.min())","I.Ts.min(),getattr(R,'nmap',0),getattr(R,'bad',0))")
open('t6.py','w').write(t)
