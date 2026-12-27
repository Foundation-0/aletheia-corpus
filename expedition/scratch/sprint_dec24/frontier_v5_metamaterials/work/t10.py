from par import *
# usage: parent rho parentlattice "th,a,kappa;..."  ; tie = kappa*a*sin(th)
pr,rho,pl,spec=sys.argv[1],float(sys.argv[2]),sys.argv[3],sys.argv[4]
mat={'duct':(1.0,0.002,0.01,0.2,0.02,1),'low':(1.0,0.004,0.02,0.05,0.02,1),'brit':(1.0,0.01,0.02,0.015,0.02,1)}[pr]
lt=2*S3/rho; nx,ny=5,6; W=nx*lt; H=ny*lt*S3/2; ne=lambda L,t:max(2,int(round(L/(lt/3)))); jobs=[]; ctl=(0.4,1e-3,4e-3,1e-4,0.04,1e-8,1200)
base={'tri':triangular(lt,W,H,1.0),'kag':kagome(lt/2,W,H,1.0)}[pl]; cr=lambda g:crack(g,W/2-1.05*lt,W/2+1.05*lt,H/2+0.11*lt)
for sp in spec.split(';'):
    if sp=='plain': f=lambda g:g; nm=pl
    else:
        th,a,k=map(float,sp.split(',')); f=lambda g,th=th,a=a,k=k:lens(g,th,a,k*a*math.sin(math.radians(th))); nm=f"{pl}-lens th{th:.0f} a{a:g} k{k:g}"
    full=density(f(base))
    for nt in (0,1):
        g=f(cr(base) if nt else base); g=dict(g,struts=[(p,q,t*rho/full) for p,q,t in g['struts']]); jobs.append((f"{pr} {nm} n{nt}",g,'tension',mat,ctl,ne,45))
go(jobs,2)
