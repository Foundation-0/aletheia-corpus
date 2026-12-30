s=open('evo.py').read()
a=s.index("            h=min(R.h,t1-t); ks=[k1]"); b=s.index("            if not np.isfinite(e)")
s=s[:a]+'''            # classical fourth order, error estimate h (k4 - k5)/10, step also limited by the shortest wave on the grid
            cap=R.cfl/(2*I.n*(I.N*np.exp(-Y[2])/I.Ts).max()*dd(t)[1]); h=min(R.h,cap,t1-t)
            k2=f(t+h/2,Y+h/2*k1); k3=f(t+h/2,Y+h/2*k2); k4=f(t+h,Y+h*k3); Yi=Y+h/6*(k1+2*k2+2*k3+k4); k5=f(t+h,Yi); er=h/10*(k4-k5)
            e=np.sqrt(np.mean((er/scales(I,Yi))**2,axis=1)).max()/R.tol
'''+s[b:]
s=s.replace("R.h=h*max(.2,.9*e**-.2)","R.h=h*max(.2,.9*e**-.25)").replace("R.h=h*min(3,.9*max(e,1e-10)**-.2)","R.h=h*min(3,.9*max(e,1e-10)**-.25)")
s=s.replace("if h==R.h or e>.1:","if h>=R.h or e>.1:").replace("k1=f(t,Y)\n                if cb","k1=f(t,Y) if R.steps==R.lastmap or 1 else k5\n                if cb")
s=s.replace("R.bmp,R.smo=bmp,smo; R","R.bmp,R.smo=bmp,smo; R.cfl=1.8; R")
open('evo.py','w').write(s)
t=open('t6.py').read().replace("t0=time.time(); last=0.","R.cfl=arg('cfl',1.8); t0=time.time(); last=0.",1)
open('t6.py','w').write(t)
