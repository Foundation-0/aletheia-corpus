import sys; sys.path.insert(0,'.')
from geom import *
import time
rho=0.15; lt=2*S3/rho; W=12*lt; Hh=14*lt*S3/2
lk=S3/rho; lh=2/S3/rho
mat=(1.0,0.002,0.01,0.2,0.05,1)
G={'tri':triangular(lt,W,Hh,1.0),'kag':kagome(lk,W,Hh,1.0),'spk2':spoked(lt,W,Hh,0.75,1.5)}
for k,g in G.items():
    print(k,len(g['nodes']),len(g['struts']),density(g))
    for ne in (4,):
        inp=solver_input(g,'tension',mat,(0.4,1e-3,5e-3,1e-5,0.05,1e-11,5000),ne)
        t=time.time(); r=run(inp); h=r['h']; A=W
        print(k,r['err']); e=h[1,1]/h[1,0]/(W*Hh)/(rho/(3-2*rho)); pk=h[:,1].max()/(W*Hh)/(0.002*rho/3); 
        en=np.trapezoid(h[:,1],h[:,0])/(W*Hh)/(0.002*rho); print('  E/EHS %.3f peak/(sy rho/3) %.3f at %.4f, end lam %.4f broken %d, SEA/(sy) %.4f'%(e,pk,h[h[:,1].argmax(),0],h[-1,0],h[-1,2],en))
        b=h[-1]; print('  energy balance: W %.6g vs el+pl+ct+rel %.6g'%(np.trapezoid(h[:,1],h[:,0]),b[3]+b[4]+b[5]+b[6]))
