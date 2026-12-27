from par import *
rho=0.15; jobs=[]
for rot in (False,True):
    D,W,H,lt=suite(rho,8,10,rot)
    for r in (1.5,2.0,2.6): D['spk%.1f'%r]=spoked(lt,W,H,1.0,r,rot,1 if rot else 0)
    for k,g in D.items():
        g=norm(g,rho); gc=crack(g,W/2-1.55*lt,W/2+1.55*lt,H/2+0.13*lt)
        ctl=(0.4,1e-3,5e-3,2e-5,0.03,1e-10,5000)
        jobs.append((k+('R' if rot else ''),g,'tension',MAT,ctl,3,50)); jobs.append((k+('R' if rot else '')+' notch%d'%gc['ncut'],gc,'tension',MAT,ctl,3,50))
go(jobs,12)
