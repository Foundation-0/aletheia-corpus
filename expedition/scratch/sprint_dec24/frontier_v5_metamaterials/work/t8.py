from par import *
pr,rho,th=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]); mode=sys.argv[4] if len(sys.argv)>4 else 'tension'
mat={'duct':(1.0,0.002,0.01,0.2,0.02,1),'low':(1.0,0.004,0.02,0.05,0.02,1),'brit':(1.0,0.01,0.02,0.015,0.02,1)}[pr]
lt=2*S3/rho; nx,ny=6,8; W=nx*lt; H=ny*lt*S3/2; ne=lambda L,t:max(2,int(round(L/(lt/3)))); jobs=[]; ctl=(0.4,1e-3,4e-3,1e-4,0.04,1e-8,1200)
for a,tie in ((3.0,1.0),(5.0,1.5)):
    base=triangular(lt,W,H,1.0); 
    for nt in (0,1):
        g0=crack(base,W/2-1.05*lt,W/2+1.05*lt,H/2+0.11*lt) if nt else base
        g=lens(g0,th,a,tie); full=density(lens(base,th,a,tie)); g=dict(g,struts=[(p,q,t*rho/full) for p,q,t in g['struts']])
        jobs.append((f"{pr} lens th{th:.0f} a{a:.0f} tie{tie} n{nt}",g,mode,mat,ctl,ne,50))
go(jobs,4)
